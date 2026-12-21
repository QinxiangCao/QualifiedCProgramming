From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1066 Require Import P1066_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1066 Require Import P1066_c_program_spec.
Import P1066_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1066.P1066_lib.
Local Open Scope sac_scope.

(*----- Function build_binomial_row -----*)

Definition build_binomial_row_safety_wit_1 :=
forall (start: (@list (@list Z))) (available: Z) (limit: Z) (choose: Z)  (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)),
  ((( &( "limb" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  (IntArray2.full choose 512 27 start )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_2 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH8 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition build_binomial_row_safety_wit_3 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_4 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_5 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (limb) (0) ((Znth 0 rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "limb" ) )) # Int  |-> limb)
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition build_binomial_row_safety_wit_6 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (limb) (0) ((Znth 0 rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "limb" ) )) # Int  |-> limb)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_7 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_8 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_9 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_10 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((( &( "length" ) )) # Int  |->_)
  **  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (0) (1) ((Znth 0 rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_11 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (length <= limit)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= (limit + 1 ))) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (((available - length ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((available - length ) + 1 )) ”
.

Definition build_binomial_row_safety_wit_12 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (length <= limit)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= (limit + 1 ))) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ ((available - length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (available - length )) ”
.

Definition build_binomial_row_safety_wit_13 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (length <= limit)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= (limit + 1 ))) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_14 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (length <= limit)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= (limit + 1 ))) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "factor" ) )) # Int  |-> ((available - length ) + 1 ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_15 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "factor" ) )) # Int  |-> ((available - length ) + 1 ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_16 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "factor" ) )) # Int  |-> 0)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_17 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (((available - length ) + 1 ) >= 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "factor" ) )) # Int  |-> ((available - length ) + 1 ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_18 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "limb" ) )) # Int  |->_)
  **  ((( &( "carry" ) )) # Int  |-> 0)
  **  ((( &( "factor" ) )) # Int  |-> 0)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_19 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (((available - length ) + 1 ) >= 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((( &( "limb" ) )) # Int  |->_)
  **  ((( &( "carry" ) )) # Int  |-> 0)
  **  ((( &( "factor" ) )) # Int  |-> ((available - length ) + 1 ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_20 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)) (PreH5 : (1 <= length)) (PreH6 : (length <= limit)) (PreH7 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH8 : (0 <= factor)) (PreH9 : (factor <= 511)) (PreH10 : (available >= length)) (PreH11 : (factor = ((available - length ) + 1 ))) (PreH12 : (0 <= limb)) (PreH13 : (limb <= 27)) (PreH14 : (0 <= carry)) (PreH15 : (carry <= 511)) (PreH16 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH17 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition build_binomial_row_safety_wit_21 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)) (PreH5 : (1 <= length)) (PreH6 : (length <= limit)) (PreH7 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH8 : (0 <= factor)) (PreH9 : (factor <= 511)) (PreH10 : (available < length)) (PreH11 : (factor = 0)) (PreH12 : (0 <= limb)) (PreH13 : (limb <= 27)) (PreH14 : (0 <= carry)) (PreH15 : (carry <= 511)) (PreH16 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH17 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition build_binomial_row_safety_wit_22 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry )) ”
) \/
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry )) ”
).

Definition build_binomial_row_safety_wit_22_split_goal_1 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <= INT_MAX) ”
.

Definition build_binomial_row_safety_wit_22_split_goal_2 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry )) ”
.

Definition build_binomial_row_safety_wit_23 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor )) ”
) \/
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor )) ”
).

Definition build_binomial_row_safety_wit_23_split_goal_1 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) <= INT_MAX) ”
.

Definition build_binomial_row_safety_wit_23_split_goal_2 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= (((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor )) ”
.

Definition build_binomial_row_safety_wit_24 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ ((length - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length - 1 )) ”
.

Definition build_binomial_row_safety_wit_25 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_26 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry )) ”
.

Definition build_binomial_row_safety_wit_27 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor )) ”
.

Definition build_binomial_row_safety_wit_28 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ ((length - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length - 1 )) ”
.

Definition build_binomial_row_safety_wit_29 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_30 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <> (INT_MIN)) \/ (1000000 <> (-1))) ”
  &&  “ (1000000 <> 0) ”
.

Definition build_binomial_row_safety_wit_31 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition build_binomial_row_safety_wit_32 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <> (INT_MIN)) \/ (1000000 <> (-1))) ”
  &&  “ (1000000 <> 0) ”
.

Definition build_binomial_row_safety_wit_33 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition build_binomial_row_safety_wit_34 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <> (INT_MIN)) \/ (1000000 <> (-1))) ”
  &&  “ (1000000 <> 0) ”
.

Definition build_binomial_row_safety_wit_35 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition build_binomial_row_safety_wit_36 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) <> (INT_MIN)) \/ (1000000 <> (-1))) ”
  &&  “ (1000000 <> 0) ”
.

Definition build_binomial_row_safety_wit_37 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "product" ) )) # Int  |-> ((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition build_binomial_row_safety_wit_38 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ))
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition build_binomial_row_safety_wit_39 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_40 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ))
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition build_binomial_row_safety_wit_41 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_42 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "remainder" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_43 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "remainder" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_44 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "limb" ) )) # Int  |->_)
  **  ((( &( "remainder" ) )) # Int  |-> 0)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition build_binomial_row_safety_wit_45 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((( &( "limb" ) )) # Int  |->_)
  **  ((( &( "remainder" ) )) # Int  |-> 0)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition build_binomial_row_safety_wit_46 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)) (PreH5 : (1 <= length)) (PreH6 : (length <= limit)) (PreH7 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH8 : (0 <= factor)) (PreH9 : (factor <= 511)) (PreH10 : (available >= length)) (PreH11 : (factor = ((available - length ) + 1 ))) (PreH12 : (carry = 0)) (PreH13 : ((-1) <= limb)) (PreH14 : (limb <= 26)) (PreH15 : (0 <= remainder)) (PreH16 : (remainder < length)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH19 : (((@Zlength Z) (product)) = 27)) (PreH20 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH21 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH22 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_47 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)) (PreH5 : (1 <= length)) (PreH6 : (length <= limit)) (PreH7 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH8 : (0 <= factor)) (PreH9 : (factor <= 511)) (PreH10 : (available < length)) (PreH11 : (factor = 0)) (PreH12 : (carry = 0)) (PreH13 : ((-1) <= limb)) (PreH14 : (limb <= 26)) (PreH15 : (0 <= remainder)) (PreH16 : (remainder < length)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH19 : (((@Zlength Z) (product)) = 27)) (PreH20 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH21 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH22 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_binomial_row_safety_wit_48 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
) \/
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
).

Definition build_binomial_row_safety_wit_48_split_goal_1 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition build_binomial_row_safety_wit_48_split_goal_2 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ ((INT_MIN) <= ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
.

Definition build_binomial_row_safety_wit_49 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ ((remainder * 1000000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (remainder * 1000000 )) ”
.

Definition build_binomial_row_safety_wit_50 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition build_binomial_row_safety_wit_51 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
) \/
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
).

Definition build_binomial_row_safety_wit_51_split_goal_1 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition build_binomial_row_safety_wit_51_split_goal_2 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ ((INT_MIN) <= ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
.

Definition build_binomial_row_safety_wit_52 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ ((remainder * 1000000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (remainder * 1000000 )) ”
.

Definition build_binomial_row_safety_wit_53 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "dividend" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition build_binomial_row_safety_wit_54 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |-> ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <> (INT_MIN)) \/ (length <> (-1))) ”
  &&  “ (length <> 0) ”
.

Definition build_binomial_row_safety_wit_55 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
  **  ((( &( "dividend" ) )) # Int  |-> ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <> (INT_MIN)) \/ (length <> (-1))) ”
  &&  “ (length <> 0) ”
.

Definition build_binomial_row_safety_wit_56 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "dividend" ) )) # Int  |-> ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <> (INT_MIN)) \/ (length <> (-1))) ”
  &&  “ (length <> 0) ”
.

Definition build_binomial_row_safety_wit_57 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "dividend" ) )) # Int  |-> ((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ))
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
|--
  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <> (INT_MIN)) \/ (length <> (-1))) ”
  &&  “ (length <> 0) ”
.

Definition build_binomial_row_safety_wit_58 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ))
|--
  “ ((limb - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb - 1 )) ”
.

Definition build_binomial_row_safety_wit_59 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_60 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ))
|--
  “ ((limb - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb - 1 )) ”
.

Definition build_binomial_row_safety_wit_61 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "factor" ) )) # Int  |-> factor)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "remainder" ) )) # Int  |-> (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_62 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition build_binomial_row_safety_wit_63 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_safety_wit_64 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition build_binomial_row_safety_wit_65 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_binomial_row_entail_wit_1 :=
(
forall (start: (@list (@list Z))) (available: Z) (limit: Z) (choose: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)),
  (IntArray2.full choose 512 27 start )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) ((Znth 0 rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth 0 rows inhabitant))) ) ”
  &&  (IntArray2.full choose 512 27 rows )
) \/
(
forall (start: (@list (@list Z))) (available: Z) (limit: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)),
  TT && emp 
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth 0 start inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) ((Znth 0 start inhabitant))) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_1_split_goal_1 :=
forall (start: (@list (@list Z))) (available: Z) (limit: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth 0 start inhabitant))) )
.

Definition build_binomial_row_entail_wit_1_split_goal_2 :=
forall (start: (@list (@list Z))) (available: Z) (limit: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= available)) (PreH2 : (available <= 511)) (PreH3 : (0 <= limit)) (PreH4 : (limit <= 511)),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) ((Znth 0 start inhabitant))) )
.

Definition build_binomial_row_entail_wit_2 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (limb) (0) ((Znth 0 rows inhabitant)))) (rows)) )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth 0 rows_2 inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth 0 rows_2 inhabitant))) ) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth 0 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (limb) (0) ((Znth 0 rows inhabitant)))) (rows)) inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth 0 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (limb) (0) ((Znth 0 rows inhabitant)))) (rows)) inhabitant))) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_2_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth 0 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (limb) (0) ((Znth 0 rows inhabitant)))) (rows)) inhabitant))) )
.

Definition build_binomial_row_entail_wit_2_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth 0 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (limb) (0) ((Znth 0 rows inhabitant)))) (rows)) inhabitant))) )
.

Definition build_binomial_row_entail_wit_3 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (0) (1) ((Znth 0 rows inhabitant)))) (rows)) )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (limit + 1 )) ”
  &&  “ (P1066BinomialPrefix available (1 - 1 ) rows_2 ) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  TT && emp 
|--
  “ (P1066BinomialPrefix available (1 - 1 ) ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (0) (1) ((Znth 0 rows inhabitant)))) (rows)) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_3_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  (P1066BinomialPrefix available (1 - 1 ) ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (0) (1) ((Znth 0 rows inhabitant)))) (rows)) )
.

Definition build_binomial_row_entail_wit_4_1 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  (IntArray2.full choose 512 27 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 511) ”
  &&  “ (available < length) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) ((Znth (length - 1 ) rows_2 inhabitant))))) * 0 )) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) ((Znth (length - 1 ) rows inhabitant))))) * 0 )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) ((Znth length rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth length rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_4_1_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  (((P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) ((Znth (length - 1 ) rows inhabitant))))) * 0 ))
.

Definition build_binomial_row_entail_wit_4_1_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) ((Znth length rows inhabitant))) )
.

Definition build_binomial_row_entail_wit_4_1_split_goal_3 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth length rows inhabitant))) )
.

Definition build_binomial_row_entail_wit_4_1_split_goal_4 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )
.

Definition build_binomial_row_entail_wit_4_1_split_goal_5 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) < 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )
.

Definition build_binomial_row_entail_wit_4_2 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (((available - length ) + 1 ) >= 0)) (PreH2 : (length <= limit)) (PreH3 : (0 <= available)) (PreH4 : (available <= 511)) (PreH5 : (0 <= limit)) (PreH6 : (limit <= 511)) (PreH7 : (1 <= length)) (PreH8 : (length <= (limit + 1 ))) (PreH9 : (P1066BinomialPrefix available (length - 1 ) rows )),
  (IntArray2.full choose 512 27 rows )
|--
  (EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= ((available - length ) + 1 )) ”
  &&  “ (((available - length ) + 1 ) <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (((available - length ) + 1 ) = ((available - length ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) ((Znth (length - 1 ) rows_2 inhabitant))))) * ((available - length ) + 1 ) )) ”
  &&  (IntArray2.full choose 512 27 rows_2 ))
  ||
  (EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= ((available - length ) + 1 )) ”
  &&  “ (((available - length ) + 1 ) <= 511) ”
  &&  “ (available < length) ”
  &&  “ (((available - length ) + 1 ) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows_2 inhabitant))))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) ((Znth (length - 1 ) rows_2 inhabitant))))) * ((available - length ) + 1 ) )) ”
  &&  (IntArray2.full choose 512 27 rows_2 ))
.

Definition build_binomial_row_entail_wit_5_1 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (factor = ((available - length ) + 1 )) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ (0 <= (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 )) ”
  &&  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ) <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows_2 inhabitant))))) + ((Z.pow (1000000) ((limb + 1 ))) * (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth (length - 1 ) rows_2 inhabitant))))) * factor )) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) + ((Z.pow (1000000) ((limb + 1 ))) * (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * ((available - length ) + 1 ) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) ÷ 1000000 ) <= 511) ”
  &&  “ (0 <= (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) ÷ 1000000 )) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_5_1_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) + ((Z.pow (1000000) ((limb + 1 ))) * (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * ((available - length ) + 1 ) ))
.

Definition build_binomial_row_entail_wit_5_1_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) )
.

Definition build_binomial_row_entail_wit_5_1_split_goal_3 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) )
.

Definition build_binomial_row_entail_wit_5_1_split_goal_4 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_5_1_split_goal_5 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_5_1_split_goal_6 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) ÷ 1000000 ) <= 511)
.

Definition build_binomial_row_entail_wit_5_1_split_goal_7 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (0 <= (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) ÷ 1000000 ))
.

Definition build_binomial_row_entail_wit_5_1_split_goal_8 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * ((available - length ) + 1 ) ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
.

Definition build_binomial_row_entail_wit_5_2 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available < length) ”
  &&  “ (factor = 0) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ (0 <= (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 )) ”
  &&  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ) <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length rows_2 inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows_2 inhabitant))))) + ((Z.pow (1000000) ((limb + 1 ))) * (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * factor ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth (length - 1 ) rows_2 inhabitant))))) * factor )) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) + ((Z.pow (1000000) ((limb + 1 ))) * (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * 0 )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) ÷ 1000000 ) <= 511) ”
  &&  “ (0 <= (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) ÷ 1000000 )) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_5_2_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) + ((Z.pow (1000000) ((limb + 1 ))) * (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * 0 ))
.

Definition build_binomial_row_entail_wit_5_2_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) )
.

Definition build_binomial_row_entail_wit_5_2_split_goal_3 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) )
.

Definition build_binomial_row_entail_wit_5_2_split_goal_4 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_5_2_split_goal_5 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_5_2_split_goal_6 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) ÷ 1000000 ) <= 511)
.

Definition build_binomial_row_entail_wit_5_2_split_goal_7 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (0 <= (((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) ÷ 1000000 ))
.

Definition build_binomial_row_entail_wit_5_2_split_goal_8 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)) * 0 ) + carry ) % ( 1000000 ) )) ((Znth length rows inhabitant)))) (rows)) )
.

Definition build_binomial_row_entail_wit_6_1 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
|--
  EX (rows_2: (@list (@list Z)))  (product: (@list Z)) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (factor = ((available - length ) + 1 )) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= 26) ”
  &&  “ (26 <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows_2 inhabitant) ) ”
  &&  “ (((@Zlength Z) (product)) = 27) ”
  &&  “ (((@sublist Z) (0) ((26 + 1 )) ((Znth length rows_2 inhabitant))) = ((@sublist Z) (0) ((26 + 1 )) (product))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows_2 inhabitant))))) * length ) + 0 ) = (P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) (product))))) ”
  &&  “ ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  TT && emp 
|--
  “ ((P1066LimbValue ((Znth length rows inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + 0 ) = (P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant)))))) ”
  &&  “ (((@Zlength Z) ((Znth length rows inhabitant))) = 27) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ (carry = 0) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_6_1_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((P1066LimbValue ((Znth length rows inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) ))
.

Definition build_binomial_row_entail_wit_6_1_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((((P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + 0 ) = (P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant))))))
.

Definition build_binomial_row_entail_wit_6_1_split_goal_3 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (((@Zlength Z) ((Znth length rows inhabitant))) = 27)
.

Definition build_binomial_row_entail_wit_6_1_split_goal_4 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )
.

Definition build_binomial_row_entail_wit_6_1_split_goal_5 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )
.

Definition build_binomial_row_entail_wit_6_1_split_goal_6 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (carry = 0)
.

Definition build_binomial_row_entail_wit_6_2 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
|--
  EX (rows_2: (@list (@list Z)))  (product: (@list Z)) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available < length) ”
  &&  “ (factor = 0) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= 26) ”
  &&  “ (26 <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows_2 inhabitant) ) ”
  &&  “ (((@Zlength Z) (product)) = 27) ”
  &&  “ (((@sublist Z) (0) ((26 + 1 )) ((Znth length rows_2 inhabitant))) = ((@sublist Z) (0) ((26 + 1 )) (product))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows_2 inhabitant))))) * length ) + 0 ) = (P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) (product))))) ”
  &&  “ ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  TT && emp 
|--
  “ ((P1066LimbValue ((Znth length rows inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + 0 ) = (P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant)))))) ”
  &&  “ (((@Zlength Z) ((Znth length rows inhabitant))) = 27) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ (carry = 0) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_6_2_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((P1066LimbValue ((Znth length rows inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) ))
.

Definition build_binomial_row_entail_wit_6_2_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((((P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + 0 ) = (P1066LimbValue (((@sublist Z) ((26 + 1 )) (27) ((Znth length rows inhabitant))))))
.

Definition build_binomial_row_entail_wit_6_2_split_goal_3 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (((@Zlength Z) ((Znth length rows inhabitant))) = 27)
.

Definition build_binomial_row_entail_wit_6_2_split_goal_4 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )
.

Definition build_binomial_row_entail_wit_6_2_split_goal_5 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )
.

Definition build_binomial_row_entail_wit_6_2_split_goal_6 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (carry = 0)
.

Definition build_binomial_row_entail_wit_7_1 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
|--
  EX (rows_2: (@list (@list Z)))  (product_2: (@list Z)) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (factor = ((available - length ) + 1 )) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= (limb - 1 )) ”
  &&  “ ((limb - 1 ) <= 26) ”
  &&  “ (0 <= (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) )) ”
  &&  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows_2 inhabitant) ) ”
  &&  “ (((@Zlength Z) (product_2)) = 27) ”
  &&  “ (((@sublist Z) (0) (((limb - 1 ) + 1 )) ((Znth length rows_2 inhabitant))) = ((@sublist Z) (0) (((limb - 1 ) + 1 )) (product_2))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length rows_2 inhabitant))))) * length ) + (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) ) = (P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) (product_2))))) ”
  &&  “ ((P1066LimbValue (product_2)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  TT && emp 
|--
  “ ((P1066LimbValue ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * length ) + (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) ) = (P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant)))))) ”
  &&  “ (((@Zlength Z) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = 27) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) < length) ”
  &&  “ (0 <= (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) )) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_7_1_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((P1066LimbValue ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) ))
.

Definition build_binomial_row_entail_wit_7_1_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((((P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * length ) + (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) ) = (P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))))
.

Definition build_binomial_row_entail_wit_7_1_split_goal_3 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (((@Zlength Z) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = 27)
.

Definition build_binomial_row_entail_wit_7_1_split_goal_4 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((@Forall Z) (Z.ge (999999)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_7_1_split_goal_5 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((@Forall Z) (Z.le (0)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_7_1_split_goal_6 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) < length)
.

Definition build_binomial_row_entail_wit_7_1_split_goal_7 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (0 <= (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ))
.

Definition build_binomial_row_entail_wit_7_1_split_goal_8 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
.

Definition build_binomial_row_entail_wit_7_2 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
|--
  EX (rows_2: (@list (@list Z)))  (product_2: (@list Z)) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows_2 ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available < length) ”
  &&  “ (factor = 0) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= (limb - 1 )) ”
  &&  “ ((limb - 1 ) <= 26) ”
  &&  “ (0 <= (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) )) ”
  &&  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows_2 inhabitant) ) ”
  &&  “ (((@Zlength Z) (product_2)) = 27) ”
  &&  “ (((@sublist Z) (0) (((limb - 1 ) + 1 )) ((Znth length rows_2 inhabitant))) = ((@sublist Z) (0) (((limb - 1 ) + 1 )) (product_2))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length rows_2 inhabitant))))) * length ) + (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) ) = (P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) (product_2))))) ”
  &&  “ ((P1066LimbValue (product_2)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  TT && emp 
|--
  “ ((P1066LimbValue ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * length ) + (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) ) = (P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant)))))) ”
  &&  “ (((@Zlength Z) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = 27) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) ) ”
  &&  “ ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) < length) ”
  &&  “ (0 <= (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) )) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_7_2_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((P1066LimbValue ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = (length * (LucasBinomialCoefficient (available) (length)) ))
.

Definition build_binomial_row_entail_wit_7_2_split_goal_2 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((((P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))) * length ) + (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) ) = (P1066LimbValue (((@sublist Z) (((limb - 1 ) + 1 )) (27) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))))))
.

Definition build_binomial_row_entail_wit_7_2_split_goal_3 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (((@Zlength Z) ((Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant))) = 27)
.

Definition build_binomial_row_entail_wit_7_2_split_goal_4 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((@Forall Z) (Z.ge (999999)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_7_2_split_goal_5 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((@Forall Z) (Z.le (0)) (Znth length ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) inhabitant) )
.

Definition build_binomial_row_entail_wit_7_2_split_goal_6 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ) < length)
.

Definition build_binomial_row_entail_wit_7_2_split_goal_7 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (0 <= (((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) % ( length ) ))
.

Definition build_binomial_row_entail_wit_7_2_split_goal_8 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (P1066BinomialPrefix available (length - 1 ) ((@replace_Znth (@list Z)) (length) (((@replace_Znth Z) (limb) ((((remainder * 1000000 ) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) ÷ length )) ((Znth length rows inhabitant)))) (rows)) )
.

Definition build_binomial_row_entail_wit_8_1 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= (length + 1 )) ”
  &&  “ ((length + 1 ) <= (limit + 1 )) ”
  &&  “ (P1066BinomialPrefix available ((length + 1 ) - 1 ) rows_2 ) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  TT && emp 
|--
  “ (P1066BinomialPrefix available ((length + 1 ) - 1 ) rows ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_8_1_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (P1066BinomialPrefix available ((length + 1 ) - 1 ) rows )
.

Definition build_binomial_row_entail_wit_8_2 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= (length + 1 )) ”
  &&  “ ((length + 1 ) <= (limit + 1 )) ”
  &&  “ (P1066BinomialPrefix available ((length + 1 ) - 1 ) rows_2 ) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  TT && emp 
|--
  “ (P1066BinomialPrefix available ((length + 1 ) - 1 ) rows ) ”
  &&  emp
).

Definition build_binomial_row_entail_wit_8_2_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (P1066BinomialPrefix available ((length + 1 ) - 1 ) rows )
.

Definition build_binomial_row_return_wit_1 :=
(
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (length > limit)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= (limit + 1 ))) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )),
  (IntArray2.full choose 512 27 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  (IntArray2.full choose 512 27 rows_2 )
) \/
(
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (length > limit)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= (limit + 1 ))) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )),
  TT && emp 
|--
  “ (P1066BinomialPrefix available limit rows ) ”
  &&  emp
).

Definition build_binomial_row_return_wit_1_split_goal_1 :=
forall (available: Z) (limit: Z) (rows: (@list (@list Z))) (length: Z)  (PreH1 : (length > limit)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= (limit + 1 ))) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )),
  (P1066BinomialPrefix available limit rows )
.

Definition build_binomial_row_partial_solve_wit_1 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) ) ”
  &&  ((((choose + (0 * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (0 * (27 * sizeof(INT)))) limb 0 27 (Znth 0 rows inhabitant) )
  **  (IntArray2.missing_i choose 0 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_2 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (limb: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (0 <= limb)) (PreH7 : (limb <= 27)) (PreH8 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )) (PreH9 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) )),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb >= 27) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth 0 rows inhabitant))) ) ”
  &&  ((((choose + (0 * (27 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (0 * (27 * sizeof(INT)))) 0 0 27 (Znth 0 rows inhabitant) )
  **  (IntArray2.missing_i choose 0 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_3 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (factor = ((available - length ) + 1 )) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor )) ”
  &&  ((((choose + ((length - 1 ) * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |-> ((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)))
  **  (IntArray.missing_i (choose + ((length - 1 ) * (27 * sizeof(INT)))) limb 0 27 (Znth (length - 1 ) rows inhabitant) )
  **  (IntArray2.missing_i choose (length - 1 ) 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_4 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available < length) ”
  &&  “ (factor = 0) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor )) ”
  &&  ((((choose + ((length - 1 ) * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |-> ((@Znth Z) (limb) ((Znth (length - 1 ) rows inhabitant)) (0)))
  **  (IntArray.missing_i (choose + ((length - 1 ) * (27 * sizeof(INT)))) limb 0 27 (Znth (length - 1 ) rows inhabitant) )
  **  (IntArray2.missing_i choose (length - 1 ) 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_5 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (factor = ((available - length ) + 1 )) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_6 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (length: Z) (factor: Z) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (0 <= limb)) (PreH14 : (limb <= 27)) (PreH15 : (0 <= carry)) (PreH16 : (carry <= 511)) (PreH17 : ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) )) (PreH18 : ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH20 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) )) (PreH21 : (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available < length) ”
  &&  “ (factor = 0) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (length - 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) ((Znth length rows inhabitant))) ) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) ((Znth (length - 1 ) rows inhabitant))))) * factor )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_7 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb >= 0) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (factor = ((available - length ) + 1 )) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= limb) ”
  &&  “ (limb <= 26) ”
  &&  “ (0 <= remainder) ”
  &&  “ (remainder < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (((@Zlength Z) (product)) = 27) ”
  &&  “ (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product))))) ”
  &&  “ ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |-> ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)))
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_8 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb >= 0) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available < length) ”
  &&  “ (factor = 0) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= limb) ”
  &&  “ (limb <= 26) ”
  &&  “ (0 <= remainder) ”
  &&  “ (remainder < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (((@Zlength Z) (product)) = 27) ”
  &&  “ (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product))))) ”
  &&  “ ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |-> ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)))
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_9 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available >= length)) (PreH12 : (factor = ((available - length ) + 1 ))) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb >= 0) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available >= length) ”
  &&  “ (factor = ((available - length ) + 1 )) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= limb) ”
  &&  “ (limb <= 26) ”
  &&  “ (0 <= remainder) ”
  &&  “ (remainder < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (((@Zlength Z) (product)) = 27) ”
  &&  “ (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product))))) ”
  &&  “ ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
.

Definition build_binomial_row_partial_solve_wit_10 :=
forall (available: Z) (limit: Z) (choose: Z) (rows: (@list (@list Z))) (product: (@list Z)) (length: Z) (factor: Z) (carry: Z) (limb: Z) (remainder: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 0)) (PreH2 : (0 <= available)) (PreH3 : (available <= 511)) (PreH4 : (0 <= limit)) (PreH5 : (limit <= 511)) (PreH6 : (1 <= length)) (PreH7 : (length <= limit)) (PreH8 : (P1066BinomialPrefix available (length - 1 ) rows )) (PreH9 : (0 <= factor)) (PreH10 : (factor <= 511)) (PreH11 : (available < length)) (PreH12 : (factor = 0)) (PreH13 : (carry = 0)) (PreH14 : ((-1) <= limb)) (PreH15 : (limb <= 26)) (PreH16 : (0 <= remainder)) (PreH17 : (remainder < length)) (PreH18 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH19 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH20 : (((@Zlength Z) (product)) = 27)) (PreH21 : (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product)))) (PreH22 : ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product)))))) (PreH23 : ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) ))),
  (IntArray2.full choose 512 27 rows )
|--
  “ (limb >= 0) ”
  &&  “ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= limit) ”
  &&  “ (P1066BinomialPrefix available (length - 1 ) rows ) ”
  &&  “ (0 <= factor) ”
  &&  “ (factor <= 511) ”
  &&  “ (available < length) ”
  &&  “ (factor = 0) ”
  &&  “ (carry = 0) ”
  &&  “ ((-1) <= limb) ”
  &&  “ (limb <= 26) ”
  &&  “ (0 <= remainder) ”
  &&  “ (remainder < length) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (((@Zlength Z) (product)) = 27) ”
  &&  “ (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))) = ((@sublist Z) (0) ((limb + 1 )) (product))) ”
  &&  “ ((((P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) ((Znth length rows inhabitant))))) * length ) + remainder ) = (P1066LimbValue (((@sublist Z) ((limb + 1 )) (27) (product))))) ”
  &&  “ ((P1066LimbValue (product)) = (length * (LucasBinomialCoefficient (available) (length)) )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
.

(*----- Function add_binomial -----*)

Definition add_binomial_safety_wit_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((( &( "carry" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition add_binomial_safety_wit_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((( &( "limb" ) )) # Int  |->_)
  **  ((( &( "carry" ) )) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition add_binomial_safety_wit_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : (0 <= limb)) (PreH4 : (limb <= 27)) (PreH5 : (0 <= carry)) (PreH6 : (carry <= 1)) (PreH7 : ((@Forall Z) (Z.le (0)) input )) (PreH8 : ((@Forall Z) (Z.ge (999999)) input )) (PreH9 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH10 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH14 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH15 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH16 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition add_binomial_safety_wit_4 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry )) ”
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry )) ”
).

Definition add_binomial_safety_wit_4_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) <= INT_MAX) ”
.

Definition add_binomial_safety_wit_4_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry )) ”
.

Definition add_binomial_safety_wit_5 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
).

Definition add_binomial_safety_wit_5_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition add_binomial_safety_wit_5_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ ((INT_MIN) <= ((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
.

Definition add_binomial_safety_wit_6 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |-> (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) <> (INT_MIN)) \/ (1000000 <> (-1))) ”
  &&  “ (1000000 <> 0) ”
.

Definition add_binomial_safety_wit_7 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "sum" ) )) # Int  |-> (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition add_binomial_safety_wit_8 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "sum" ) )) # Int  |-> (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) <> (INT_MIN)) \/ (1000000 <> (-1))) ”
  &&  “ (1000000 <> 0) ”
.

Definition add_binomial_safety_wit_9 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "sum" ) )) # Int  |-> (((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> carry)
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition add_binomial_safety_wit_10 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ))
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition add_binomial_safety_wit_11 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "carry" ) )) # Int  |-> ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add_binomial_entail_wit_1 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result: (@list Z)) ,
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ (((@sublist Z) (0) (27) (result)) = ((@sublist Z) (0) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (0) (result)))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) (input)))) + (P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) )) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) (0) (input)))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) (input)))) + (P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (input)) ) ”
  &&  emp
).

Definition add_binomial_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  (((P1066LimbValue (((@sublist Z) (0) (0) (input)))) + ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) (input)))) + (P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) ))
.

Definition add_binomial_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) (input)) )
.

Definition add_binomial_entail_wit_1_split_goal_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (input)) )
.

Definition add_binomial_entail_wit_2 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result_2: (@list Z)) ,
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ (0 <= ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 )) ”
  &&  “ (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ) <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ (((@sublist Z) ((limb + 1 )) (27) (result_2)) = ((@sublist Z) ((limb + 1 )) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (result_2)))) + ((Z.pow (1000000) ((limb + 1 ))) * ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) + (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) )) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))))) + ((Z.pow (1000000) ((limb + 1 ))) * ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) + (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) )) ”
  &&  “ (((@sublist Z) ((limb + 1 )) (27) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))) = ((@sublist Z) ((limb + 1 )) (27) (input))) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))) ) ”
  &&  “ (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ) <= 1) ”
  &&  “ (0 <= ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 )) ”
  &&  emp
).

Definition add_binomial_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))))) + ((Z.pow (1000000) ((limb + 1 ))) * ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ) ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) + (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) ))
.

Definition add_binomial_entail_wit_2_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (((@sublist Z) ((limb + 1 )) (27) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))) = ((@sublist Z) ((limb + 1 )) (27) (input)))
.

Definition add_binomial_entail_wit_2_split_goal_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))) )
.

Definition add_binomial_entail_wit_2_split_goal_4 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) % ( 1000000 ) )) (result)))) )
.

Definition add_binomial_entail_wit_2_split_goal_5 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ) <= 1)
.

Definition add_binomial_entail_wit_2_split_goal_6 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (0 <= ((((Znth limb result 0) + ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) + carry ) ÷ 1000000 ))
.

Definition add_binomial_return_wit_1 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result_2: (@list Z)) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  emp
).

Definition add_binomial_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((P1066LimbValue (result)) = ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))
.

Definition add_binomial_return_wit_1_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.ge (999999)) result )
.

Definition add_binomial_return_wit_1_split_goal_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.le (0)) result )
.

Definition add_binomial_partial_solve_wit_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) )) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |-> (Znth limb result 0))
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
.

Definition add_binomial_partial_solve_wit_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |-> ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)))
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
  **  (IntArray.full answer 27 result )
.

Definition add_binomial_partial_solve_wit_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (carry: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= carry)) (PreH7 : (carry <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
|--
  “ (limb < 27) ”
  &&  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) + ((Z.pow (1000000) (limb)) * carry ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) + (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) )) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
.

(*----- Function subtract_binomial -----*)

Definition subtract_binomial_safety_wit_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((( &( "borrow" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subtract_binomial_safety_wit_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((( &( "limb" ) )) # Int  |->_)
  **  ((( &( "borrow" ) )) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subtract_binomial_safety_wit_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : (0 <= limb)) (PreH4 : (limb <= 27)) (PreH5 : (0 <= borrow)) (PreH6 : (borrow <= 1)) (PreH7 : ((@Forall Z) (Z.le (0)) input )) (PreH8 : ((@Forall Z) (Z.ge (999999)) input )) (PreH9 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH10 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH14 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH15 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH16 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition subtract_binomial_safety_wit_4 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) ”
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) ”
).

Definition subtract_binomial_safety_wit_4_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) <= INT_MAX) ”
.

Definition subtract_binomial_safety_wit_4_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ ((INT_MIN) <= (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) ”
.

Definition subtract_binomial_safety_wit_5 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
).

Definition subtract_binomial_safety_wit_5_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition subtract_binomial_safety_wit_5_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ ((INT_MIN) <= ((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) )) ”
.

Definition subtract_binomial_safety_wit_6 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |-> (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> borrow)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subtract_binomial_safety_wit_7 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |-> (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subtract_binomial_safety_wit_8 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |-> (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 0)
|--
  “ (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) ”
.

Definition subtract_binomial_safety_wit_9 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |-> (((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 0)
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition subtract_binomial_safety_wit_10 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
  **  ((( &( "difference" ) )) # Int  |-> ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 ))
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition subtract_binomial_safety_wit_11 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 1)
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition subtract_binomial_safety_wit_12 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition subtract_binomial_safety_wit_13 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 0)
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition subtract_binomial_safety_wit_14 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  ((( &( "borrow" ) )) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition subtract_binomial_entail_wit_1 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result: (@list Z)) ,
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ (((@sublist Z) (0) (27) (result)) = ((@sublist Z) (0) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (0) (result)))) - ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) (input)))) - (P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) )) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) (0) (input)))) - ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) (input)))) - (P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (input)) ) ”
  &&  emp
).

Definition subtract_binomial_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  (((P1066LimbValue (((@sublist Z) (0) (0) (input)))) - ((Z.pow (1000000) (0)) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) (0) (input)))) - (P1066LimbValue (((@sublist Z) (0) (0) ((Znth length rows inhabitant))))) ))
.

Definition subtract_binomial_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (0) (input)) )
.

Definition subtract_binomial_entail_wit_1_split_goal_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= length)) (PreH2 : (length < 512)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (999999)) input )) (PreH5 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH6 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH7 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH8 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (input)) )
.

Definition subtract_binomial_entail_wit_2_1 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result_2: (@list Z)) ,
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ (((@sublist Z) ((limb + 1 )) (27) (result_2)) = ((@sublist Z) ((limb + 1 )) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (result_2)))) - ((Z.pow (1000000) ((limb + 1 ))) * 1 ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) - (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) )) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))))) - ((Z.pow (1000000) ((limb + 1 ))) * 1 ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) - (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) )) ”
  &&  “ (((@sublist Z) ((limb + 1 )) (27) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))) = ((@sublist Z) ((limb + 1 )) (27) (input))) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))) ) ”
  &&  emp
).

Definition subtract_binomial_entail_wit_2_1_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))))) - ((Z.pow (1000000) ((limb + 1 ))) * 1 ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) - (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) ))
.

Definition subtract_binomial_entail_wit_2_1_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (((@sublist Z) ((limb + 1 )) (27) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))) = ((@sublist Z) ((limb + 1 )) (27) (input)))
.

Definition subtract_binomial_entail_wit_2_1_split_goal_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))) )
.

Definition subtract_binomial_entail_wit_2_1_split_goal_4 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) + 1000000 )) (result)))) )
.

Definition subtract_binomial_entail_wit_2_2 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)) )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result_2: (@list Z)) ,
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ (((@sublist Z) ((limb + 1 )) (27) (result_2)) = ((@sublist Z) ((limb + 1 )) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (result_2)))) - ((Z.pow (1000000) ((limb + 1 ))) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) - (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) )) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  TT && emp 
|--
  “ (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))))) - ((Z.pow (1000000) ((limb + 1 ))) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) - (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) )) ”
  &&  “ (((@sublist Z) ((limb + 1 )) (27) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))) = ((@sublist Z) ((limb + 1 )) (27) (input))) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))) ) ”
  &&  emp
).

Definition subtract_binomial_entail_wit_2_2_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))))) - ((Z.pow (1000000) ((limb + 1 ))) * 0 ) ) = ((P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) (input)))) - (P1066LimbValue (((@sublist Z) (0) ((limb + 1 )) ((Znth length rows inhabitant))))) ))
.

Definition subtract_binomial_entail_wit_2_2_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (((@sublist Z) ((limb + 1 )) (27) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))) = ((@sublist Z) ((limb + 1 )) (27) (input)))
.

Definition subtract_binomial_entail_wit_2_2_split_goal_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))) )
.

Definition subtract_binomial_entail_wit_2_2_split_goal_4 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow )) (result)))) )
.

Definition subtract_binomial_return_wit_1 :=
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result_2: (@list Z)) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
) \/
(
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  emp
).

Definition subtract_binomial_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((P1066LimbValue (result)) = ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))
.

Definition subtract_binomial_return_wit_1_split_goal_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.ge (999999)) result )
.

Definition subtract_binomial_return_wit_1_split_goal_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb >= 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  ((@Forall Z) (Z.le (0)) result )
.

Definition subtract_binomial_partial_solve_wit_1 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= borrow) ”
  &&  “ (borrow <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) )) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |-> (Znth limb result 0))
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
.

Definition subtract_binomial_partial_solve_wit_2 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : (limb < 27)) (PreH2 : (0 <= length)) (PreH3 : (length < 512)) (PreH4 : (0 <= limb)) (PreH5 : (limb <= 27)) (PreH6 : (0 <= borrow)) (PreH7 : (borrow <= 1)) (PreH8 : ((@Forall Z) (Z.le (0)) input )) (PreH9 : ((@Forall Z) (Z.ge (999999)) input )) (PreH10 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH11 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH13 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH15 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH16 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH17 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (limb < 27) ”
  &&  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= borrow) ”
  &&  “ (borrow <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) )) ”
  &&  ((((choose + (length * (27 * sizeof(INT)))) + (limb * sizeof(INT)))) # Int  |-> ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)))
  **  (IntArray.missing_i (choose + (length * (27 * sizeof(INT)))) limb 0 27 (Znth length rows inhabitant) )
  **  (IntArray2.missing_i choose length 0 512 27 rows )
  **  (IntArray.full answer 27 result )
.

Definition subtract_binomial_partial_solve_wit_3 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
|--
  “ ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) < 0) ”
  &&  “ (limb < 27) ”
  &&  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= borrow) ”
  &&  “ (borrow <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) )) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
.

Definition subtract_binomial_partial_solve_wit_4 :=
forall (input: (@list Z)) (rows: (@list (@list Z))) (answer: Z) (choose: Z) (length: Z) (result: (@list Z)) (limb: Z) (borrow: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0)) (PreH2 : (limb < 27)) (PreH3 : (0 <= length)) (PreH4 : (length < 512)) (PreH5 : (0 <= limb)) (PreH6 : (limb <= 27)) (PreH7 : (0 <= borrow)) (PreH8 : (borrow <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) input )) (PreH10 : ((@Forall Z) (Z.ge (999999)) input )) (PreH11 : ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) )) (PreH12 : ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) )) (PreH13 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH14 : ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) )) (PreH15 : (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input)))) (PreH16 : (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH17 : (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27)))) (PreH18 : (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) ))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 result )
|--
  “ ((((Znth limb result 0) - ((@Znth Z) (limb) ((Znth length rows inhabitant)) (0)) ) - borrow ) >= 0) ”
  &&  “ (limb < 27) ”
  &&  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ (0 <= borrow) ”
  &&  “ (borrow <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ (((@sublist Z) (limb) (27) (result)) = ((@sublist Z) (limb) (27) (input))) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (((P1066LimbValue (((@sublist Z) (0) (limb) (result)))) - ((Z.pow (1000000) (limb)) * borrow ) ) = ((P1066LimbValue (((@sublist Z) (0) (limb) (input)))) - (P1066LimbValue (((@sublist Z) (0) (limb) ((Znth length rows inhabitant))))) )) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
.

(*----- Function count_increasing_radix_numbers -----*)

Definition count_increasing_radix_numbers_safety_wit_1 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)),
  ((( &( "radix" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_2 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)),
  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "radix" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_3 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((radix * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radix * 2 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_4 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_increasing_radix_numbers_safety_wit_5 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "radix" ) )) # Int  |-> (radix * 2 ))
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((bit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bit + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_6 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "radix" ) )) # Int  |-> (radix * 2 ))
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_7 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "available" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((radix - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (radix - 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_8 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "available" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_9 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((w <> (INT_MIN)) \/ (k <> (-1))) ”
  &&  “ (k <> 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_10 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((( &( "spare" ) )) # Int  |->_)
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((w <> (INT_MIN)) \/ (k <> (-1))) ”
  &&  “ (k <> 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_11 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w ÷ k ) < (radix - 1 ))) (PreH2 : (bit >= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (0 <= bit)) (PreH8 : (bit <= k)) (PreH9 : (1 <= radix)) (PreH10 : (radix <= 512)) (PreH11 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_12 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w % ( k ) ) > 0)) (PreH2 : ((w ÷ k ) < (radix - 1 ))) (PreH3 : (bit >= k)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (0 <= bit)) (PreH9 : (bit <= k)) (PreH10 : (1 <= radix)) (PreH11 : (radix <= 512)) (PreH12 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((w ÷ k ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((w ÷ k ) + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_13 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w % ( k ) ) > 0)) (PreH2 : ((w ÷ k ) < (radix - 1 ))) (PreH3 : (bit >= k)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (0 <= bit)) (PreH9 : (bit <= k)) (PreH10 : (1 <= radix)) (PreH11 : (radix <= 512)) (PreH12 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_14 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (((w ÷ k ) + 1 ) > (radix - 1 ))) (PreH2 : ((w % ( k ) ) > 0)) (PreH3 : ((w ÷ k ) < (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> ((w ÷ k ) + 1 ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_15 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w ÷ k ) > (radix - 1 ))) (PreH2 : ((w % ( k ) ) <= 0)) (PreH3 : ((w ÷ k ) < (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_16 :=
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limb" ) )) # Int  |->_)
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "limit" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_17 :=
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limb" ) )) # Int  |->_)
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "limit" ) )) # Int  |-> ((w ÷ k ) + 1 ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_18 :=
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limb" ) )) # Int  |->_)
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_19 :=
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limb" ) )) # Int  |->_)
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_20 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)) (PreH5 : (radix = (available + 1 ))) (PreH6 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH7 : (1 <= available)) (PreH8 : (available <= 511)) (PreH9 : (full_2 = (w ÷ k ))) (PreH10 : (0 <= full_2)) (PreH11 : (full_2 <= 30000)) (PreH12 : (spare = (w % ( k ) ))) (PreH13 : (0 <= spare)) (PreH14 : (spare < k)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= available)) (PreH17 : (full_2 < available)) (PreH18 : (spare = 0)) (PreH19 : (limit = full_2)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition count_increasing_radix_numbers_safety_wit_21 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)) (PreH5 : (radix = (available + 1 ))) (PreH6 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH7 : (1 <= available)) (PreH8 : (available <= 511)) (PreH9 : (full_2 = (w ÷ k ))) (PreH10 : (0 <= full_2)) (PreH11 : (full_2 <= 30000)) (PreH12 : (spare = (w % ( k ) ))) (PreH13 : (0 <= spare)) (PreH14 : (spare < k)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= available)) (PreH17 : (full_2 < available)) (PreH18 : (spare > 0)) (PreH19 : (limit = (full_2 + 1 ))) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition count_increasing_radix_numbers_safety_wit_22 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)) (PreH5 : (radix = (available + 1 ))) (PreH6 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH7 : (1 <= available)) (PreH8 : (available <= 511)) (PreH9 : (full_2 = (w ÷ k ))) (PreH10 : (0 <= full_2)) (PreH11 : (full_2 <= 30000)) (PreH12 : (spare = (w % ( k ) ))) (PreH13 : (0 <= spare)) (PreH14 : (spare < k)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= available)) (PreH17 : (available <= full_2)) (PreH18 : (limit = available)) (PreH19 : (P1066BinomialPrefix available limit rows )) (PreH20 : (0 <= limb)) (PreH21 : (limb <= 27)) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH23 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition count_increasing_radix_numbers_safety_wit_23 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_24 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_25 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_26 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_27 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_28 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_29 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_30 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((limb + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limb + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_31 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "limb" ) )) # Int  |-> limb)
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_32 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb >= 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_increasing_radix_numbers_safety_wit_33 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb >= 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_increasing_radix_numbers_safety_wit_34 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb >= 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_increasing_radix_numbers_safety_wit_35 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length <= full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_36 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length <= full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_37 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length <= full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (2 <= length)) (PreH22 : (full_2 < 2)) (PreH23 : (length = 2)) (PreH24 : (length <= (available + 1 ))) (PreH25 : ((@Forall Z) (Z.le (0)) result )) (PreH26 : ((@Forall Z) (Z.ge (999999)) result )) (PreH27 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_38 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare > 0)) (PreH21 : (limit = (full_2 + 1 ))) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_39 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_40 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare = 0)) (PreH24 : (limit = full_2)) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_41 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare = 0)) (PreH24 : (limit = full_2)) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_42 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_43 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_44 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_45 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_46 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (2 <= length)) (PreH22 : (full_2 >= 2)) (PreH23 : (length <= (full_2 + 1 ))) (PreH24 : (length <= (available + 1 ))) (PreH25 : ((@Forall Z) (Z.le (0)) result )) (PreH26 : ((@Forall Z) (Z.ge (999999)) result )) (PreH27 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_47 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (2 <= length)) (PreH22 : (full_2 < 2)) (PreH23 : (length = 2)) (PreH24 : (length <= (available + 1 ))) (PreH25 : ((@Forall Z) (Z.le (0)) result )) (PreH26 : ((@Forall Z) (Z.ge (999999)) result )) (PreH27 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_48 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_49 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_50 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_51 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > full_2)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_52 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (length > available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_53 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare > 0)) (PreH21 : (limit = (full_2 + 1 ))) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_54 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare > 0)) (PreH21 : (limit = (full_2 + 1 ))) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 < 2)) (PreH25 : (length = 2)) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_55 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare > 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_56 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare > 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 < 2)) (PreH25 : (length = 2)) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_57 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare > 0)) (PreH2 : (length > available)) (PreH3 : (length <= full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (available <= full_2)) (PreH21 : (limit = available)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_58 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare > 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare > 0)) (PreH21 : (limit = (full_2 + 1 ))) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 < 2)) (PreH25 : (length = 2)) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_59 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare > 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare > 0)) (PreH21 : (limit = (full_2 + 1 ))) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_60 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare > 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_61 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare > 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_62 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (1 > full_2)) (PreH2 : (spare > 0)) (PreH3 : (length > available)) (PreH4 : (length <= full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 >= 2)) (PreH26 : (length <= (full_2 + 1 ))) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_63 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (1 > full_2)) (PreH2 : (spare > 0)) (PreH3 : (length > full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (full_2 < available)) (PreH21 : (spare > 0)) (PreH22 : (limit = (full_2 + 1 ))) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 >= 2)) (PreH26 : (length <= (full_2 + 1 ))) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_64 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (1 > full_2)) (PreH2 : (spare > 0)) (PreH3 : (length > full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (available <= full_2)) (PreH21 : (limit = available)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 < 2)) (PreH25 : (length = 2)) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_65 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (1 > full_2)) (PreH2 : (spare > 0)) (PreH3 : (length > full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (available <= full_2)) (PreH21 : (limit = available)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_66 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_67 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 < 2)) (PreH27 : (length = 2)) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_68 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_69 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 < 2)) (PreH26 : (length = 2)) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_70 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 >= 2)) (PreH26 : (length <= (full_2 + 1 ))) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_71 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_72 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 < 2)) (PreH27 : (length = 2)) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_73 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "high" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_74 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 < 2)) (PreH27 : (length = 2)) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "high" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_increasing_radix_numbers_safety_wit_75 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit >= spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 < spare)) (PreH22 : (1 <= full_2)) (PreH23 : (full_2 < available)) (PreH24 : (0 <= bit)) (PreH25 : (bit <= spare)) (PreH26 : (1 <= high)) (PreH27 : (high <= (available + 1 ))) (PreH28 : (high = (Z.pow (2) (bit)))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_76 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 < spare)) (PreH22 : (1 <= full_2)) (PreH23 : (full_2 < available)) (PreH24 : (0 <= bit)) (PreH25 : (bit <= spare)) (PreH26 : (1 <= high)) (PreH27 : (high <= (available + 1 ))) (PreH28 : (high = (Z.pow (2) (bit)))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_77 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit >= spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_78 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ False ”
.

Definition count_increasing_radix_numbers_safety_wit_79 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((high * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (high * 2 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_80 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_increasing_radix_numbers_safety_wit_81 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> (high * 2 ))
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((bit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bit + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_82 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "high" ) )) # Int  |-> (high * 2 ))
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_83 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit >= spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((full_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (full_2 + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_84 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit >= spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_85 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH4 : (bit >= spare)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (0 < spare)) (PreH26 : (1 <= full_2)) (PreH27 : (full_2 < available)) (PreH28 : (0 <= bit)) (PreH29 : (bit <= spare)) (PreH30 : (1 <= high)) (PreH31 : (high <= (available + 1 ))) (PreH32 : (high = (Z.pow (2) (bit)))) (PreH33 : ((@Forall Z) (Z.le (0)) result )) (PreH34 : ((@Forall Z) (Z.ge (999999)) result )) (PreH35 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((full_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (full_2 + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_86 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH4 : (bit >= spare)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (0 < spare)) (PreH26 : (1 <= full_2)) (PreH27 : (full_2 < available)) (PreH28 : (0 <= bit)) (PreH29 : (bit <= spare)) (PreH30 : (1 <= high)) (PreH31 : (high <= (available + 1 ))) (PreH32 : (high = (Z.pow (2) (bit)))) (PreH33 : ((@Forall Z) (Z.le (0)) result )) (PreH34 : ((@Forall Z) (Z.ge (999999)) result )) (PreH35 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((available - high ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((available - high ) + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_87 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH4 : (bit >= spare)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (0 < spare)) (PreH26 : (1 <= full_2)) (PreH27 : (full_2 < available)) (PreH28 : (0 <= bit)) (PreH29 : (bit <= spare)) (PreH30 : (1 <= high)) (PreH31 : (high <= (available + 1 ))) (PreH32 : (high = (Z.pow (2) (bit)))) (PreH33 : ((@Forall Z) (Z.le (0)) result )) (PreH34 : ((@Forall Z) (Z.ge (999999)) result )) (PreH35 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((available - high ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (available - high )) ”
.

Definition count_increasing_radix_numbers_safety_wit_88 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH4 : (bit >= spare)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (0 < spare)) (PreH26 : (1 <= full_2)) (PreH27 : (full_2 < available)) (PreH28 : (0 <= bit)) (PreH29 : (bit <= spare)) (PreH30 : (1 <= high)) (PreH31 : (high <= (available + 1 ))) (PreH32 : (high = (Z.pow (2) (bit)))) (PreH33 : ((@Forall Z) (Z.le (0)) result )) (PreH34 : ((@Forall Z) (Z.ge (999999)) result )) (PreH35 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_89 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH4 : (bit >= spare)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (0 < spare)) (PreH26 : (1 <= full_2)) (PreH27 : (full_2 < available)) (PreH28 : (0 <= bit)) (PreH29 : (bit <= spare)) (PreH30 : (1 <= high)) (PreH31 : (high <= (available + 1 ))) (PreH32 : (high = (Z.pow (2) (bit)))) (PreH33 : ((@Forall Z) (Z.le (0)) result )) (PreH34 : ((@Forall Z) (Z.ge (999999)) result )) (PreH35 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_safety_wit_90 :=
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH2 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH3 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH4 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH5 : (bit >= spare)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (0 < spare)) (PreH27 : (1 <= full_2)) (PreH28 : (full_2 < available)) (PreH29 : (0 <= bit)) (PreH30 : (bit <= spare)) (PreH31 : (1 <= high)) (PreH32 : (high <= (available + 1 ))) (PreH33 : (high = (Z.pow (2) (bit)))) (PreH34 : ((@Forall Z) (Z.le (0)) result )) (PreH35 : ((@Forall Z) (Z.ge (999999)) result )) (PreH36 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((full_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (full_2 + 1 )) ”
.

Definition count_increasing_radix_numbers_safety_wit_91 :=
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH2 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH3 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH4 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH5 : (bit >= spare)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (0 < spare)) (PreH27 : (1 <= full_2)) (PreH28 : (full_2 < available)) (PreH29 : (0 <= bit)) (PreH30 : (bit <= spare)) (PreH31 : (1 <= high)) (PreH32 : (high <= (available + 1 ))) (PreH33 : (high = (Z.pow (2) (bit)))) (PreH34 : ((@Forall Z) (Z.le (0)) result )) (PreH35 : ((@Forall Z) (Z.ge (999999)) result )) (PreH36 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_increasing_radix_numbers_entail_wit_1 :=
(
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)),
  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 512) ”
  &&  “ (1 = (Z.pow (2) (0))) ”
  &&  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)),
  TT && emp 
|--
  “ (1 = (Z.pow (2) (0))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_1_split_goal_1 :=
forall (k: Z) (w: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 9)) (PreH3 : (1 <= w)) (PreH4 : (w <= 30000)),
  (1 = (Z.pow (2) (0)))
.

Definition count_increasing_radix_numbers_entail_wit_2 :=
(
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (0 <= (bit + 1 )) ”
  &&  “ ((bit + 1 ) <= k) ”
  &&  “ (1 <= (radix * 2 )) ”
  &&  “ ((radix * 2 ) <= 512) ”
  &&  “ ((radix * 2 ) = (Z.pow (2) ((bit + 1 )))) ”
  &&  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  TT && emp 
|--
  “ ((radix * 2 ) = (Z.pow (2) ((bit + 1 )))) ”
  &&  “ ((radix * 2 ) <= 512) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_2_split_goal_1 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((radix * 2 ) = (Z.pow (2) ((bit + 1 ))))
.

Definition count_increasing_radix_numbers_entail_wit_2_split_goal_2 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z)  (PreH1 : (bit < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (0 <= bit)) (PreH7 : (bit <= k)) (PreH8 : (1 <= radix)) (PreH9 : (radix <= 512)) (PreH10 : (radix = (Z.pow (2) (bit)))),
  ((radix * 2 ) <= 512)
.

Definition count_increasing_radix_numbers_entail_wit_3_1 :=
(
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = ((radix - 1 ) + 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ ((w ÷ k ) = (w ÷ k )) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= 30000) ”
  &&  “ ((w % ( k ) ) = (w % ( k ) )) ”
  &&  “ (0 <= (w % ( k ) )) ”
  &&  “ ((w % ( k ) ) < k) ”
  &&  “ (0 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= (w ÷ k )) ”
  &&  “ ((radix - 1 ) = (radix - 1 )) ”
  &&  “ (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ ((w % ( k ) ) < k) ”
  &&  “ (0 <= (w % ( k ) )) ”
  &&  “ ((w ÷ k ) <= 30000) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_3_1_split_goal_1 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_1_split_goal_2 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_1_split_goal_3 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((w % ( k ) ) < k)
.

Definition count_increasing_radix_numbers_entail_wit_3_1_split_goal_4 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (0 <= (w % ( k ) ))
.

Definition count_increasing_radix_numbers_entail_wit_3_1_split_goal_5 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((w ÷ k ) <= 30000)
.

Definition count_increasing_radix_numbers_entail_wit_3_1_split_goal_6 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (1 <= (radix - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_1_split_goal_7 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (radix - 1 ) rows )) (PreH2 : ((w ÷ k ) > (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((radix - 1 ) = ((Z.pow (2) (k)) - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_2 :=
(
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = ((radix - 1 ) + 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ ((w ÷ k ) = (w ÷ k )) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= 30000) ”
  &&  “ ((w % ( k ) ) = (w % ( k ) )) ”
  &&  “ (0 <= (w % ( k ) )) ”
  &&  “ ((w % ( k ) ) < k) ”
  &&  “ (0 <= ((w ÷ k ) + 1 )) ”
  &&  “ (((w ÷ k ) + 1 ) <= (radix - 1 )) ”
  &&  “ ((w ÷ k ) < (radix - 1 )) ”
  &&  “ ((w % ( k ) ) > 0) ”
  &&  “ (((w ÷ k ) + 1 ) = ((w ÷ k ) + 1 )) ”
  &&  “ (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ (0 <= ((w ÷ k ) + 1 )) ”
  &&  “ ((w % ( k ) ) < k) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_3_2_split_goal_1 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_2_split_goal_2 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_2_split_goal_3 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (0 <= ((w ÷ k ) + 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_2_split_goal_4 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((w % ( k ) ) < k)
.

Definition count_increasing_radix_numbers_entail_wit_3_2_split_goal_5 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (0 <= (w ÷ k ))
.

Definition count_increasing_radix_numbers_entail_wit_3_2_split_goal_6 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (1 <= (radix - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_2_split_goal_7 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) ((w ÷ k ) + 1 ) rows )) (PreH2 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) > 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((radix - 1 ) = ((Z.pow (2) (k)) - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_3 :=
(
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = ((radix - 1 ) + 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ ((w ÷ k ) = (w ÷ k )) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= 30000) ”
  &&  “ ((w % ( k ) ) = (w % ( k ) )) ”
  &&  “ (0 <= (w % ( k ) )) ”
  &&  “ ((w % ( k ) ) < k) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) = (radix - 1 )) ”
  &&  “ (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ ((w % ( k ) ) < k) ”
  &&  “ (0 <= (w % ( k ) )) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_3_3_split_goal_1 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_3_split_goal_2 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_3_split_goal_3 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((w % ( k ) ) < k)
.

Definition count_increasing_radix_numbers_entail_wit_3_3_split_goal_4 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (0 <= (w % ( k ) ))
.

Definition count_increasing_radix_numbers_entail_wit_3_3_split_goal_5 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (1 <= (radix - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_3_split_goal_6 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w ÷ k ) >= (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((radix - 1 ) = ((Z.pow (2) (k)) - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_4 :=
(
forall (output: (@list Z)) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (IntArray2.full choose 512 27 rows )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = ((radix - 1 ) + 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ ((w ÷ k ) = (w ÷ k )) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= 30000) ”
  &&  “ ((w % ( k ) ) = (w % ( k ) )) ”
  &&  “ (0 <= (w % ( k ) )) ”
  &&  “ ((w % ( k ) ) < k) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= (radix - 1 )) ”
  &&  “ ((w ÷ k ) < (radix - 1 )) ”
  &&  “ ((w % ( k ) ) = 0) ”
  &&  “ ((w ÷ k ) = (w ÷ k )) ”
  &&  “ (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (result)) ) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) ) ”
  &&  “ ((w % ( k ) ) = 0) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ (0 <= (w % ( k ) )) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ (1 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) = ((Z.pow (2) (k)) - 1 )) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_1 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_2 :=
forall (output: (@list Z)) (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (output)) )
.

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_3 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((w % ( k ) ) = 0)
.

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_4 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (0 <= (w ÷ k ))
.

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_5 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (0 <= (w % ( k ) ))
.

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_6 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (0 <= (w ÷ k ))
.

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_7 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  (1 <= (radix - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_3_4_split_goal_8 :=
forall (k: Z) (w: Z) (bit: Z) (radix: Z) (rows: (@list (@list Z)))  (PreH1 : (P1066BinomialPrefix (radix - 1 ) (w ÷ k ) rows )) (PreH2 : ((w ÷ k ) <= (radix - 1 ))) (PreH3 : ((w % ( k ) ) <= 0)) (PreH4 : ((w ÷ k ) < (radix - 1 ))) (PreH5 : (bit >= k)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (0 <= bit)) (PreH11 : (bit <= k)) (PreH12 : (1 <= radix)) (PreH13 : (radix <= 512)) (PreH14 : (radix = (Z.pow (2) (bit)))),
  ((radix - 1 ) = ((Z.pow (2) (k)) - 1 ))
.

Definition count_increasing_radix_numbers_entail_wit_4_1 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare = 0) ”
  &&  “ (limit = full_2) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) ) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_4_1_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) )
.

Definition count_increasing_radix_numbers_entail_wit_4_1_split_goal_2 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) )
.

Definition count_increasing_radix_numbers_entail_wit_4_2 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) ) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_4_2_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) )
.

Definition count_increasing_radix_numbers_entail_wit_4_2_split_goal_2 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) )
.

Definition count_increasing_radix_numbers_entail_wit_4_3 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 ((@replace_Znth Z) (limb) (0) (result)) )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (available <= full_2) ”
  &&  “ (limit = available) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (0 <= (limb + 1 )) ”
  &&  “ ((limb + 1 ) <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (result_2)) ) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) ) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_4_3_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) )
.

Definition count_increasing_radix_numbers_entail_wit_4_3_split_goal_2 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((limb + 1 )) (((@replace_Znth Z) (limb) (0) (result)))) )
.

Definition count_increasing_radix_numbers_entail_wit_5_1 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb >= 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  (EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare = 0) ”
  &&  “ (limit = full_2) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= 2) ”
  &&  “ (full_2 < 2) ”
  &&  “ (2 = 2) ”
  &&  “ (2 <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) (2))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra ))
  ||
  (EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare = 0) ”
  &&  “ (limit = full_2) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= 2) ”
  &&  “ (full_2 >= 2) ”
  &&  “ (2 <= (full_2 + 1 )) ”
  &&  “ (2 <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) (2))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra ))
.

Definition count_increasing_radix_numbers_entail_wit_5_2 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb >= 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  (EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= 2) ”
  &&  “ (full_2 < 2) ”
  &&  “ (2 = 2) ”
  &&  “ (2 <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) (2))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra ))
  ||
  (EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= 2) ”
  &&  “ (full_2 >= 2) ”
  &&  “ (2 <= (full_2 + 1 )) ”
  &&  “ (2 <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) (2))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra ))
.

Definition count_increasing_radix_numbers_entail_wit_5_3 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb >= 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  (EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (available <= full_2) ”
  &&  “ (limit = available) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= 2) ”
  &&  “ (full_2 < 2) ”
  &&  “ (2 = 2) ”
  &&  “ (2 <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) (2))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra ))
  ||
  (EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (available <= full_2) ”
  &&  “ (limit = available) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= 2) ”
  &&  “ (full_2 >= 2) ”
  &&  “ (2 <= (full_2 + 1 )) ”
  &&  “ (2 <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) (2))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra ))
.

Definition count_increasing_radix_numbers_entail_wit_6_1 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare = 0)) (PreH24 : (limit = full_2)) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_3: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare = 0) ”
  &&  “ (limit = full_2) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= (length + 1 )) ”
  &&  “ (full_2 >= 2) ”
  &&  “ ((length + 1 ) <= (full_2 + 1 )) ”
  &&  “ ((length + 1 ) <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_3 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_3 ) ”
  &&  “ ((P1066LimbValue (result_3)) = (P1066FullLengths (available) ((length + 1 )))) ”
  &&  (IntArray.full answer 27 result_3 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare = 0)) (PreH24 : (limit = full_2)) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((length + 1 )))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_6_1_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare = 0)) (PreH24 : (limit = full_2)) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((length + 1 ))))
.

Definition count_increasing_radix_numbers_entail_wit_6_2 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_3: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= (length + 1 )) ”
  &&  “ (full_2 >= 2) ”
  &&  “ ((length + 1 ) <= (full_2 + 1 )) ”
  &&  “ ((length + 1 ) <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_3 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_3 ) ”
  &&  “ ((P1066LimbValue (result_3)) = (P1066FullLengths (available) ((length + 1 )))) ”
  &&  (IntArray.full answer 27 result_3 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((length + 1 )))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_6_2_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (2 <= length)) (PreH27 : (full_2 >= 2)) (PreH28 : (length <= (full_2 + 1 ))) (PreH29 : (length <= (available + 1 ))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((length + 1 ))))
.

Definition count_increasing_radix_numbers_entail_wit_6_3 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_3: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (available <= full_2) ”
  &&  “ (limit = available) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (2 <= (length + 1 )) ”
  &&  “ (full_2 >= 2) ”
  &&  “ ((length + 1 ) <= (full_2 + 1 )) ”
  &&  “ ((length + 1 ) <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_3 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_3 ) ”
  &&  “ ((P1066LimbValue (result_3)) = (P1066FullLengths (available) ((length + 1 )))) ”
  &&  (IntArray.full answer 27 result_3 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((length + 1 )))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_6_3_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ))) (PreH4 : (length <= available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((length + 1 ))))
.

Definition count_increasing_radix_numbers_entail_wit_7_1 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (0 < spare) ”
  &&  “ (1 <= full_2) ”
  &&  “ (full_2 < available) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= spare) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (available + 1 )) ”
  &&  “ (1 = (Z.pow (2) (0))) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((full_2 + 1 )))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) (((w ÷ k ) + 1 )))) ”
  &&  “ (1 = (Z.pow (2) (0))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_7_1_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066FullLengths (available) (((w ÷ k ) + 1 ))))
.

Definition count_increasing_radix_numbers_entail_wit_7_1_split_goal_2 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (1 = (Z.pow (2) (0)))
.

Definition count_increasing_radix_numbers_entail_wit_7_2 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 < 2)) (PreH27 : (length = 2)) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (0 < spare) ”
  &&  “ (1 <= full_2) ”
  &&  “ (full_2 < available) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= spare) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (available + 1 )) ”
  &&  “ (1 = (Z.pow (2) (0))) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((full_2 + 1 )))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 < 2)) (PreH27 : (length = 2)) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) (((w ÷ k ) + 1 )))) ”
  &&  “ (1 = (Z.pow (2) (0))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_7_2_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 < 2)) (PreH27 : (length = 2)) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066FullLengths (available) (((w ÷ k ) + 1 ))))
.

Definition count_increasing_radix_numbers_entail_wit_7_2_split_goal_2 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 < available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 < 2)) (PreH27 : (length = 2)) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (1 = (Z.pow (2) (0)))
.

Definition count_increasing_radix_numbers_entail_wit_8 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows_2 ) ”
  &&  “ (0 < spare) ”
  &&  “ (1 <= full_2) ”
  &&  “ (full_2 < available) ”
  &&  “ (0 <= (bit + 1 )) ”
  &&  “ ((bit + 1 ) <= spare) ”
  &&  “ (1 <= (high * 2 )) ”
  &&  “ ((high * 2 ) <= (available + 1 )) ”
  &&  “ ((high * 2 ) = (Z.pow (2) ((bit + 1 )))) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066FullLengths (available) ((full_2 + 1 )))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 extra )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  TT && emp 
|--
  “ ((high * 2 ) = (Z.pow (2) ((bit + 1 )))) ”
  &&  “ ((high * 2 ) <= (available + 1 )) ”
  &&  emp
).

Definition count_increasing_radix_numbers_entail_wit_8_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((high * 2 ) = (Z.pow (2) ((bit + 1 ))))
.

Definition count_increasing_radix_numbers_entail_wit_8_split_goal_2 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  (PreH1 : (bit < spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((high * 2 ) <= (available + 1 ))
.

Definition count_increasing_radix_numbers_return_wit_1 :=
(
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z))) (result_3: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_3 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_3 )) (PreH3 : ((P1066LimbValue (result_3)) = ((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth (full_2 + 1 ) rows_2 inhabitant))) ))) (PreH4 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH5 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH6 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH7 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH8 : (bit >= spare)) (PreH9 : (1 <= k)) (PreH10 : (k <= 9)) (PreH11 : (1 <= w)) (PreH12 : (w <= 30000)) (PreH13 : (radix = (available + 1 ))) (PreH14 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH15 : (1 <= available)) (PreH16 : (available <= 511)) (PreH17 : (full_2 = (w ÷ k ))) (PreH18 : (0 <= full_2)) (PreH19 : (full_2 <= 30000)) (PreH20 : (spare = (w % ( k ) ))) (PreH21 : (0 <= spare)) (PreH22 : (spare < k)) (PreH23 : (0 <= limit)) (PreH24 : (limit <= available)) (PreH25 : (full_2 < available)) (PreH26 : (spare > 0)) (PreH27 : (limit = (full_2 + 1 ))) (PreH28 : (P1066BinomialPrefix available limit rows )) (PreH29 : (0 < spare)) (PreH30 : (1 <= full_2)) (PreH31 : (full_2 < available)) (PreH32 : (0 <= bit)) (PreH33 : (bit <= spare)) (PreH34 : (1 <= high)) (PreH35 : (high <= (available + 1 ))) (PreH36 : (high = (Z.pow (2) (bit)))) (PreH37 : ((@Forall Z) (Z.le (0)) result )) (PreH38 : ((@Forall Z) (Z.ge (999999)) result )) (PreH39 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result_3 )
  **  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray2.full choose 512 27 rows )
|--
  EX (result_4: (@list Z))  (rows_3: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_4 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_4 ) ”
  &&  “ ((P1066LimbValue (result_4)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_4 )
  **  (IntArray2.full choose 512 27 rows_3 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z))) (result_3: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_3 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_3 )) (PreH3 : ((P1066LimbValue (result_3)) = ((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth (full_2 + 1 ) rows_2 inhabitant))) ))) (PreH4 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH5 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH6 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH7 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH8 : (bit >= spare)) (PreH9 : (1 <= k)) (PreH10 : (k <= 9)) (PreH11 : (1 <= w)) (PreH12 : (w <= 30000)) (PreH13 : (radix = (available + 1 ))) (PreH14 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH15 : (1 <= available)) (PreH16 : (available <= 511)) (PreH17 : (full_2 = (w ÷ k ))) (PreH18 : (0 <= full_2)) (PreH19 : (full_2 <= 30000)) (PreH20 : (spare = (w % ( k ) ))) (PreH21 : (0 <= spare)) (PreH22 : (spare < k)) (PreH23 : (0 <= limit)) (PreH24 : (limit <= available)) (PreH25 : (full_2 < available)) (PreH26 : (spare > 0)) (PreH27 : (limit = (full_2 + 1 ))) (PreH28 : (P1066BinomialPrefix available limit rows )) (PreH29 : (0 < spare)) (PreH30 : (1 <= full_2)) (PreH31 : (full_2 < available)) (PreH32 : (0 <= bit)) (PreH33 : (bit <= spare)) (PreH34 : (1 <= high)) (PreH35 : (high <= (available + 1 ))) (PreH36 : (high = (Z.pow (2) (bit)))) (PreH37 : ((@Forall Z) (Z.le (0)) result )) (PreH38 : ((@Forall Z) (Z.ge (999999)) result )) (PreH39 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  TT && emp 
|--
  “ ((P1066LimbValue (result_3)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_1_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z))) (result_3: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_3 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_3 )) (PreH3 : ((P1066LimbValue (result_3)) = ((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth (full_2 + 1 ) rows_2 inhabitant))) ))) (PreH4 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH5 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH6 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH7 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH8 : (bit >= spare)) (PreH9 : (1 <= k)) (PreH10 : (k <= 9)) (PreH11 : (1 <= w)) (PreH12 : (w <= 30000)) (PreH13 : (radix = (available + 1 ))) (PreH14 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH15 : (1 <= available)) (PreH16 : (available <= 511)) (PreH17 : (full_2 = (w ÷ k ))) (PreH18 : (0 <= full_2)) (PreH19 : (full_2 <= 30000)) (PreH20 : (spare = (w % ( k ) ))) (PreH21 : (0 <= spare)) (PreH22 : (spare < k)) (PreH23 : (0 <= limit)) (PreH24 : (limit <= available)) (PreH25 : (full_2 < available)) (PreH26 : (spare > 0)) (PreH27 : (limit = (full_2 + 1 ))) (PreH28 : (P1066BinomialPrefix available limit rows )) (PreH29 : (0 < spare)) (PreH30 : (1 <= full_2)) (PreH31 : (full_2 < available)) (PreH32 : (0 <= bit)) (PreH33 : (bit <= spare)) (PreH34 : (1 <= high)) (PreH35 : (high <= (available + 1 ))) (PreH36 : (high = (Z.pow (2) (bit)))) (PreH37 : ((@Forall Z) (Z.le (0)) result )) (PreH38 : ((@Forall Z) (Z.ge (999999)) result )) (PreH39 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((P1066LimbValue (result_3)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_2 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (1 > full_2)) (PreH2 : (spare > 0)) (PreH3 : (length > full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (full_2 < available)) (PreH21 : (spare > 0)) (PreH22 : (limit = (full_2 + 1 ))) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 < 2)) (PreH26 : (length = 2)) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (1 > full_2)) (PreH2 : (spare > 0)) (PreH3 : (length > full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (full_2 < available)) (PreH21 : (spare > 0)) (PreH22 : (limit = (full_2 + 1 ))) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 < 2)) (PreH26 : (length = 2)) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_2_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (1 > full_2)) (PreH2 : (spare > 0)) (PreH3 : (length > full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (full_2 < available)) (PreH21 : (spare > 0)) (PreH22 : (limit = (full_2 + 1 ))) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 < 2)) (PreH26 : (length = 2)) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_3 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_3_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_4 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_4_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 < 2)) (PreH24 : (length = 2)) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_5 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_5_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_6 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 < 2)) (PreH25 : (length = 2)) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 < 2)) (PreH25 : (length = 2)) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_6_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 < 2)) (PreH25 : (length = 2)) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_7 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > available)) (PreH3 : (length <= full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (available <= full_2)) (PreH21 : (limit = available)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > available)) (PreH3 : (length <= full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (available <= full_2)) (PreH21 : (limit = available)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_7_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (spare <= 0)) (PreH2 : (length > available)) (PreH3 : (length <= full_2)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (radix = (available + 1 ))) (PreH9 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH10 : (1 <= available)) (PreH11 : (available <= 511)) (PreH12 : (full_2 = (w ÷ k ))) (PreH13 : (0 <= full_2)) (PreH14 : (full_2 <= 30000)) (PreH15 : (spare = (w % ( k ) ))) (PreH16 : (0 <= spare)) (PreH17 : (spare < k)) (PreH18 : (0 <= limit)) (PreH19 : (limit <= available)) (PreH20 : (available <= full_2)) (PreH21 : (limit = available)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_8 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 >= 2)) (PreH26 : (length <= (full_2 + 1 ))) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 >= 2)) (PreH26 : (length <= (full_2 + 1 ))) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_8_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 >= 2)) (PreH26 : (length <= (full_2 + 1 ))) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_9 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 < 2)) (PreH26 : (length = 2)) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 < 2)) (PreH26 : (length = 2)) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_9_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > full_2)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (available <= full_2)) (PreH22 : (limit = available)) (PreH23 : (P1066BinomialPrefix available limit rows )) (PreH24 : (2 <= length)) (PreH25 : (full_2 < 2)) (PreH26 : (length = 2)) (PreH27 : (length <= (available + 1 ))) (PreH28 : ((@Forall Z) (Z.le (0)) result )) (PreH29 : ((@Forall Z) (Z.ge (999999)) result )) (PreH30 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_return_wit_10 :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  EX (result_2: (@list Z))  (rows_2: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows_2 )
  **  (IntArray2.full restricted 512 27 rest )
) \/
(
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  TT && emp 
|--
  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  emp
).

Definition count_increasing_radix_numbers_return_wit_10_split_goal_1 :=
forall (k: Z) (w: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  (PreH1 : (full_2 >= available)) (PreH2 : (1 <= full_2)) (PreH3 : (spare > 0)) (PreH4 : (length > available)) (PreH5 : (length <= full_2)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (available <= full_2)) (PreH23 : (limit = available)) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (2 <= length)) (PreH26 : (full_2 >= 2)) (PreH27 : (length <= (full_2 + 1 ))) (PreH28 : (length <= (available + 1 ))) (PreH29 : ((@Forall Z) (Z.le (0)) result )) (PreH30 : ((@Forall Z) (Z.ge (999999)) result )) (PreH31 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((P1066LimbValue (result)) = (P1066Count (k) (w)))
.

Definition count_increasing_radix_numbers_partial_solve_wit_1 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w ÷ k ) > (radix - 1 ))) (PreH2 : ((w ÷ k ) >= (radix - 1 ))) (PreH3 : (bit >= k)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (0 <= bit)) (PreH9 : (bit <= k)) (PreH10 : (1 <= radix)) (PreH11 : (radix <= 512)) (PreH12 : (radix = (Z.pow (2) (bit)))),
  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ (0 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ ((w ÷ k ) > (radix - 1 )) ”
  &&  “ ((w ÷ k ) >= (radix - 1 )) ”
  &&  “ (bit >= k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit <= k) ”
  &&  “ (1 <= radix) ”
  &&  “ (radix <= 512) ”
  &&  “ (radix = (Z.pow (2) (bit))) ”
  &&  (IntArray2.full choose 512 27 initial )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_2_pure :=
(
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH2 : ((w % ( k ) ) > 0)) (PreH3 : ((w ÷ k ) < (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> ((w ÷ k ) + 1 ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((w ÷ k ) + 1 )) ”
) \/
(
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (radix <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : ((radix - 1 ) <= INT_MAX)) (PreH5 : ((w ÷ k ) <= INT_MAX)) (PreH6 : ((w % ( k ) ) <= INT_MAX)) (PreH7 : (((w ÷ k ) + 1 ) <= INT_MAX)) (PreH8 : (radix >= INT_MIN)) (PreH9 : (w >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : ((radix - 1 ) >= INT_MIN)) (PreH12 : ((w ÷ k ) >= INT_MIN)) (PreH13 : ((w % ( k ) ) >= INT_MIN)) (PreH14 : (((w ÷ k ) + 1 ) >= INT_MIN)) (PreH15 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH16 : ((w % ( k ) ) > 0)) (PreH17 : ((w ÷ k ) < (radix - 1 ))) (PreH18 : (bit >= k)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (0 <= bit)) (PreH24 : (bit <= k)) (PreH25 : (1 <= radix)) (PreH26 : (radix <= 512)) (PreH27 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> ((w ÷ k ) + 1 ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((w ÷ k ) + 1 )) ”
).

Definition count_increasing_radix_numbers_partial_solve_wit_2_pure_split_goal_1 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (radix <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : ((radix - 1 ) <= INT_MAX)) (PreH5 : ((w ÷ k ) <= INT_MAX)) (PreH6 : ((w % ( k ) ) <= INT_MAX)) (PreH7 : (((w ÷ k ) + 1 ) <= INT_MAX)) (PreH8 : (radix >= INT_MIN)) (PreH9 : (w >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : ((radix - 1 ) >= INT_MIN)) (PreH12 : ((w ÷ k ) >= INT_MIN)) (PreH13 : ((w % ( k ) ) >= INT_MIN)) (PreH14 : (((w ÷ k ) + 1 ) >= INT_MIN)) (PreH15 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH16 : ((w % ( k ) ) > 0)) (PreH17 : ((w ÷ k ) < (radix - 1 ))) (PreH18 : (bit >= k)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (0 <= bit)) (PreH24 : (bit <= k)) (PreH25 : (1 <= radix)) (PreH26 : (radix <= 512)) (PreH27 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> ((w ÷ k ) + 1 ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((w ÷ k ) + 1 )) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_2_aux :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (((w ÷ k ) + 1 ) <= (radix - 1 ))) (PreH2 : ((w % ( k ) ) > 0)) (PreH3 : ((w ÷ k ) < (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ (0 <= ((w ÷ k ) + 1 )) ”
  &&  “ (((w ÷ k ) + 1 ) <= 511) ”
  &&  “ (((w ÷ k ) + 1 ) <= (radix - 1 )) ”
  &&  “ ((w % ( k ) ) > 0) ”
  &&  “ ((w ÷ k ) < (radix - 1 )) ”
  &&  “ (bit >= k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit <= k) ”
  &&  “ (1 <= radix) ”
  &&  “ (radix <= 512) ”
  &&  “ (radix = (Z.pow (2) (bit))) ”
  &&  (IntArray2.full choose 512 27 initial )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_2 := count_increasing_radix_numbers_partial_solve_wit_2_pure -> count_increasing_radix_numbers_partial_solve_wit_2_aux.

Definition count_increasing_radix_numbers_partial_solve_wit_3 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w ÷ k ) <= (radix - 1 ))) (PreH2 : ((w ÷ k ) >= (radix - 1 ))) (PreH3 : (bit >= k)) (PreH4 : (1 <= k)) (PreH5 : (k <= 9)) (PreH6 : (1 <= w)) (PreH7 : (w <= 30000)) (PreH8 : (0 <= bit)) (PreH9 : (bit <= k)) (PreH10 : (1 <= radix)) (PreH11 : (radix <= 512)) (PreH12 : (radix = (Z.pow (2) (bit)))),
  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= 511) ”
  &&  “ ((w ÷ k ) <= (radix - 1 )) ”
  &&  “ ((w ÷ k ) >= (radix - 1 )) ”
  &&  “ (bit >= k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit <= k) ”
  &&  “ (1 <= radix) ”
  &&  “ (radix <= 512) ”
  &&  “ (radix = (Z.pow (2) (bit))) ”
  &&  (IntArray2.full choose 512 27 initial )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_4_pure :=
(
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w ÷ k ) <= (radix - 1 ))) (PreH2 : ((w % ( k ) ) <= 0)) (PreH3 : ((w ÷ k ) < (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (w ÷ k )) ”
) \/
(
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (radix <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : ((radix - 1 ) <= INT_MAX)) (PreH5 : ((w % ( k ) ) <= INT_MAX)) (PreH6 : ((w ÷ k ) <= INT_MAX)) (PreH7 : (radix >= INT_MIN)) (PreH8 : (w >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : ((radix - 1 ) >= INT_MIN)) (PreH11 : ((w % ( k ) ) >= INT_MIN)) (PreH12 : ((w ÷ k ) >= INT_MIN)) (PreH13 : ((w ÷ k ) <= (radix - 1 ))) (PreH14 : ((w % ( k ) ) <= 0)) (PreH15 : ((w ÷ k ) < (radix - 1 ))) (PreH16 : (bit >= k)) (PreH17 : (1 <= k)) (PreH18 : (k <= 9)) (PreH19 : (1 <= w)) (PreH20 : (w <= 30000)) (PreH21 : (0 <= bit)) (PreH22 : (bit <= k)) (PreH23 : (1 <= radix)) (PreH24 : (radix <= 512)) (PreH25 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (w ÷ k )) ”
).

Definition count_increasing_radix_numbers_partial_solve_wit_4_pure_split_goal_1 :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : (radix <= INT_MAX)) (PreH2 : (w <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : ((radix - 1 ) <= INT_MAX)) (PreH5 : ((w % ( k ) ) <= INT_MAX)) (PreH6 : ((w ÷ k ) <= INT_MAX)) (PreH7 : (radix >= INT_MIN)) (PreH8 : (w >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : ((radix - 1 ) >= INT_MIN)) (PreH11 : ((w % ( k ) ) >= INT_MIN)) (PreH12 : ((w ÷ k ) >= INT_MIN)) (PreH13 : ((w ÷ k ) <= (radix - 1 ))) (PreH14 : ((w % ( k ) ) <= 0)) (PreH15 : ((w ÷ k ) < (radix - 1 ))) (PreH16 : (bit >= k)) (PreH17 : (1 <= k)) (PreH18 : (k <= 9)) (PreH19 : (1 <= w)) (PreH20 : (w <= 30000)) (PreH21 : (0 <= bit)) (PreH22 : (bit <= k)) (PreH23 : (1 <= radix)) (PreH24 : (radix <= 512)) (PreH25 : (radix = (Z.pow (2) (bit)))),
  ((( &( "limit" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "spare" ) )) # Int  |-> (w % ( k ) ))
  **  ((( &( "full" ) )) # Int  |-> (w ÷ k ))
  **  ((( &( "available" ) )) # Int  |-> (radix - 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (w ÷ k )) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_4_aux :=
forall (output: (@list Z)) (initial: (@list (@list Z))) (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (bit: Z) (radix: Z)  (PreH1 : ((w ÷ k ) <= (radix - 1 ))) (PreH2 : ((w % ( k ) ) <= 0)) (PreH3 : ((w ÷ k ) < (radix - 1 ))) (PreH4 : (bit >= k)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (0 <= bit)) (PreH10 : (bit <= k)) (PreH11 : (1 <= radix)) (PreH12 : (radix <= 512)) (PreH13 : (radix = (Z.pow (2) (bit)))),
  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (radix - 1 )) ”
  &&  “ ((radix - 1 ) <= 511) ”
  &&  “ (0 <= (w ÷ k )) ”
  &&  “ ((w ÷ k ) <= 511) ”
  &&  “ ((w ÷ k ) <= (radix - 1 )) ”
  &&  “ ((w % ( k ) ) <= 0) ”
  &&  “ ((w ÷ k ) < (radix - 1 )) ”
  &&  “ (bit >= k) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit <= k) ”
  &&  “ (1 <= radix) ”
  &&  “ (radix <= 512) ”
  &&  “ (radix = (Z.pow (2) (bit))) ”
  &&  (IntArray2.full choose 512 27 initial )
  **  (IntArray.full answer 27 output )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_4 := count_increasing_radix_numbers_partial_solve_wit_4_pure -> count_increasing_radix_numbers_partial_solve_wit_4_aux.

Definition count_increasing_radix_numbers_partial_solve_wit_5 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare = 0)) (PreH20 : (limit = full_2)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (limb < 27) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare = 0) ”
  &&  “ (limit = full_2) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_6 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 <= limb)) (PreH23 : (limb <= 27)) (PreH24 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH25 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (limb < 27) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_7 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (limb: Z)  (PreH1 : (limb < 27)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (available <= full_2)) (PreH19 : (limit = available)) (PreH20 : (P1066BinomialPrefix available limit rows )) (PreH21 : (0 <= limb)) (PreH22 : (limb <= 27)) (PreH23 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) )) (PreH24 : ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) )),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (limb < 27) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (available <= full_2) ”
  &&  “ (limit = available) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (0 <= limb) ”
  &&  “ (limb <= 27) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  “ ((@Forall Z) (Z.ge (0)) ((@sublist Z) (0) (limb) (result)) ) ”
  &&  (((answer + (limb * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answer limb 0 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_8_pure :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
) \/
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare = 0)) (PreH37 : (limit = full_2)) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
).

Definition count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_1 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare = 0)) (PreH37 : (limit = full_2)) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_2 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare = 0)) (PreH37 : (limit = full_2)) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_3 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare = 0)) (PreH37 : (limit = full_2)) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_4 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare = 0)) (PreH37 : (limit = full_2)) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_8_aux :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare = 0)) (PreH21 : (limit = full_2)) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (length <= available) ”
  &&  “ (length <= full_2) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare = 0) ”
  &&  “ (limit = full_2) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (2 <= length) ”
  &&  “ (full_2 >= 2) ”
  &&  “ (length <= (full_2 + 1 )) ”
  &&  “ (length <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) (length))) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_8 := count_increasing_radix_numbers_partial_solve_wit_8_pure -> count_increasing_radix_numbers_partial_solve_wit_8_aux.

Definition count_increasing_radix_numbers_partial_solve_wit_9_pure :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare > 0)) (PreH21 : (limit = (full_2 + 1 ))) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
) \/
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare > 0)) (PreH37 : (limit = (full_2 + 1 ))) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
).

Definition count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_1 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare > 0)) (PreH37 : (limit = (full_2 + 1 ))) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_2 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare > 0)) (PreH37 : (limit = (full_2 + 1 ))) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_3 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare > 0)) (PreH37 : (limit = (full_2 + 1 ))) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_4 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (full_2 < available)) (PreH36 : (spare > 0)) (PreH37 : (limit = (full_2 + 1 ))) (PreH38 : (P1066BinomialPrefix available limit rows )) (PreH39 : (2 <= length)) (PreH40 : (full_2 >= 2)) (PreH41 : (length <= (full_2 + 1 ))) (PreH42 : (length <= (available + 1 ))) (PreH43 : ((@Forall Z) (Z.le (0)) result )) (PreH44 : ((@Forall Z) (Z.ge (999999)) result )) (PreH45 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_9_aux :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (full_2 < available)) (PreH20 : (spare > 0)) (PreH21 : (limit = (full_2 + 1 ))) (PreH22 : (P1066BinomialPrefix available limit rows )) (PreH23 : (2 <= length)) (PreH24 : (full_2 >= 2)) (PreH25 : (length <= (full_2 + 1 ))) (PreH26 : (length <= (available + 1 ))) (PreH27 : ((@Forall Z) (Z.le (0)) result )) (PreH28 : ((@Forall Z) (Z.ge (999999)) result )) (PreH29 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (length <= available) ”
  &&  “ (length <= full_2) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (2 <= length) ”
  &&  “ (full_2 >= 2) ”
  &&  “ (length <= (full_2 + 1 )) ”
  &&  “ (length <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) (length))) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_9 := count_increasing_radix_numbers_partial_solve_wit_9_pure -> count_increasing_radix_numbers_partial_solve_wit_9_aux.

Definition count_increasing_radix_numbers_partial_solve_wit_10_pure :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
) \/
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (available <= full_2)) (PreH36 : (limit = available)) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (2 <= length)) (PreH39 : (full_2 >= 2)) (PreH40 : (length <= (full_2 + 1 ))) (PreH41 : (length <= (available + 1 ))) (PreH42 : ((@Forall Z) (Z.le (0)) result )) (PreH43 : ((@Forall Z) (Z.ge (999999)) result )) (PreH44 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
).

Definition count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_1 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (available <= full_2)) (PreH36 : (limit = available)) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (2 <= length)) (PreH39 : (full_2 >= 2)) (PreH40 : (length <= (full_2 + 1 ))) (PreH41 : (length <= (available + 1 ))) (PreH42 : ((@Forall Z) (Z.le (0)) result )) (PreH43 : ((@Forall Z) (Z.ge (999999)) result )) (PreH44 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_2 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (available <= full_2)) (PreH36 : (limit = available)) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (2 <= length)) (PreH39 : (full_2 >= 2)) (PreH40 : (length <= (full_2 + 1 ))) (PreH41 : (length <= (available + 1 ))) (PreH42 : ((@Forall Z) (Z.le (0)) result )) (PreH43 : ((@Forall Z) (Z.ge (999999)) result )) (PreH44 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_3 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (available <= full_2)) (PreH36 : (limit = available)) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (2 <= length)) (PreH39 : (full_2 >= 2)) (PreH40 : (length <= (full_2 + 1 ))) (PreH41 : (length <= (available + 1 ))) (PreH42 : ((@Forall Z) (Z.le (0)) result )) (PreH43 : ((@Forall Z) (Z.ge (999999)) result )) (PreH44 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_4 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (length >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (length <= available)) (PreH18 : (length <= full_2)) (PreH19 : (1 <= k)) (PreH20 : (k <= 9)) (PreH21 : (1 <= w)) (PreH22 : (w <= 30000)) (PreH23 : (radix = (available + 1 ))) (PreH24 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH25 : (1 <= available)) (PreH26 : (available <= 511)) (PreH27 : (full_2 = (w ÷ k ))) (PreH28 : (0 <= full_2)) (PreH29 : (full_2 <= 30000)) (PreH30 : (spare = (w % ( k ) ))) (PreH31 : (0 <= spare)) (PreH32 : (spare < k)) (PreH33 : (0 <= limit)) (PreH34 : (limit <= available)) (PreH35 : (available <= full_2)) (PreH36 : (limit = available)) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (2 <= length)) (PreH39 : (full_2 >= 2)) (PreH40 : (length <= (full_2 + 1 ))) (PreH41 : (length <= (available + 1 ))) (PreH42 : ((@Forall Z) (Z.le (0)) result )) (PreH43 : ((@Forall Z) (Z.ge (999999)) result )) (PreH44 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_10_aux :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (length <= available)) (PreH2 : (length <= full_2)) (PreH3 : (1 <= k)) (PreH4 : (k <= 9)) (PreH5 : (1 <= w)) (PreH6 : (w <= 30000)) (PreH7 : (radix = (available + 1 ))) (PreH8 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH9 : (1 <= available)) (PreH10 : (available <= 511)) (PreH11 : (full_2 = (w ÷ k ))) (PreH12 : (0 <= full_2)) (PreH13 : (full_2 <= 30000)) (PreH14 : (spare = (w % ( k ) ))) (PreH15 : (0 <= spare)) (PreH16 : (spare < k)) (PreH17 : (0 <= limit)) (PreH18 : (limit <= available)) (PreH19 : (available <= full_2)) (PreH20 : (limit = available)) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (2 <= length)) (PreH23 : (full_2 >= 2)) (PreH24 : (length <= (full_2 + 1 ))) (PreH25 : (length <= (available + 1 ))) (PreH26 : ((@Forall Z) (Z.le (0)) result )) (PreH27 : ((@Forall Z) (Z.ge (999999)) result )) (PreH28 : ((P1066LimbValue (result)) = (P1066FullLengths (available) (length)))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (length <= available) ”
  &&  “ (length <= full_2) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (available <= full_2) ”
  &&  “ (limit = available) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (2 <= length) ”
  &&  “ (full_2 >= 2) ”
  &&  “ (length <= (full_2 + 1 )) ”
  &&  “ (length <= (available + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) (length))) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_10 := count_increasing_radix_numbers_partial_solve_wit_10_pure -> count_increasing_radix_numbers_partial_solve_wit_10_aux.

Definition count_increasing_radix_numbers_partial_solve_wit_11_pure :=
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  `(Inhabited (@list Z)) (PreH1 : (bit >= spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows inhabitant))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth ((w ÷ k ) + 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth ((w ÷ k ) + 1 ) rows inhabitant) ) ”
) \/
(
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (bit >= spare)) (PreH18 : (1 <= k)) (PreH19 : (k <= 9)) (PreH20 : (1 <= w)) (PreH21 : (w <= 30000)) (PreH22 : (radix = (available + 1 ))) (PreH23 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH24 : (1 <= available)) (PreH25 : (available <= 511)) (PreH26 : (full_2 = (w ÷ k ))) (PreH27 : (0 <= full_2)) (PreH28 : (full_2 <= 30000)) (PreH29 : (spare = (w % ( k ) ))) (PreH30 : (0 <= spare)) (PreH31 : (spare < k)) (PreH32 : (0 <= limit)) (PreH33 : (limit <= available)) (PreH34 : (full_2 < available)) (PreH35 : (spare > 0)) (PreH36 : (limit = (full_2 + 1 ))) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (0 < spare)) (PreH39 : (1 <= full_2)) (PreH40 : (full_2 < available)) (PreH41 : (0 <= bit)) (PreH42 : (bit <= spare)) (PreH43 : (1 <= high)) (PreH44 : (high <= (available + 1 ))) (PreH45 : (high = (Z.pow (2) (bit)))) (PreH46 : ((@Forall Z) (Z.le (0)) result )) (PreH47 : ((@Forall Z) (Z.ge (999999)) result )) (PreH48 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth ((w ÷ k ) + 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth ((w ÷ k ) + 1 ) rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
).

Definition count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_1 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (bit >= spare)) (PreH18 : (1 <= k)) (PreH19 : (k <= 9)) (PreH20 : (1 <= w)) (PreH21 : (w <= 30000)) (PreH22 : (radix = (available + 1 ))) (PreH23 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH24 : (1 <= available)) (PreH25 : (available <= 511)) (PreH26 : (full_2 = (w ÷ k ))) (PreH27 : (0 <= full_2)) (PreH28 : (full_2 <= 30000)) (PreH29 : (spare = (w % ( k ) ))) (PreH30 : (0 <= spare)) (PreH31 : (spare < k)) (PreH32 : (0 <= limit)) (PreH33 : (limit <= available)) (PreH34 : (full_2 < available)) (PreH35 : (spare > 0)) (PreH36 : (limit = (full_2 + 1 ))) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (0 < spare)) (PreH39 : (1 <= full_2)) (PreH40 : (full_2 < available)) (PreH41 : (0 <= bit)) (PreH42 : (bit <= spare)) (PreH43 : (1 <= high)) (PreH44 : (high <= (available + 1 ))) (PreH45 : (high = (Z.pow (2) (bit)))) (PreH46 : ((@Forall Z) (Z.le (0)) result )) (PreH47 : ((@Forall Z) (Z.ge (999999)) result )) (PreH48 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.le (0)) (Znth ((w ÷ k ) + 1 ) rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_2 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (bit >= spare)) (PreH18 : (1 <= k)) (PreH19 : (k <= 9)) (PreH20 : (1 <= w)) (PreH21 : (w <= 30000)) (PreH22 : (radix = (available + 1 ))) (PreH23 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH24 : (1 <= available)) (PreH25 : (available <= 511)) (PreH26 : (full_2 = (w ÷ k ))) (PreH27 : (0 <= full_2)) (PreH28 : (full_2 <= 30000)) (PreH29 : (spare = (w % ( k ) ))) (PreH30 : (0 <= spare)) (PreH31 : (spare < k)) (PreH32 : (0 <= limit)) (PreH33 : (limit <= available)) (PreH34 : (full_2 < available)) (PreH35 : (spare > 0)) (PreH36 : (limit = (full_2 + 1 ))) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (0 < spare)) (PreH39 : (1 <= full_2)) (PreH40 : (full_2 < available)) (PreH41 : (0 <= bit)) (PreH42 : (bit <= spare)) (PreH43 : (1 <= high)) (PreH44 : (high <= (available + 1 ))) (PreH45 : (high = (Z.pow (2) (bit)))) (PreH46 : ((@Forall Z) (Z.le (0)) result )) (PreH47 : ((@Forall Z) (Z.ge (999999)) result )) (PreH48 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ ((@Forall Z) (Z.ge (999999)) (Znth ((w ÷ k ) + 1 ) rows inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_3 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (bit >= spare)) (PreH18 : (1 <= k)) (PreH19 : (k <= 9)) (PreH20 : (1 <= w)) (PreH21 : (w <= 30000)) (PreH22 : (radix = (available + 1 ))) (PreH23 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH24 : (1 <= available)) (PreH25 : (available <= 511)) (PreH26 : (full_2 = (w ÷ k ))) (PreH27 : (0 <= full_2)) (PreH28 : (full_2 <= 30000)) (PreH29 : (spare = (w % ( k ) ))) (PreH30 : (0 <= spare)) (PreH31 : (spare < k)) (PreH32 : (0 <= limit)) (PreH33 : (limit <= available)) (PreH34 : (full_2 < available)) (PreH35 : (spare > 0)) (PreH36 : (limit = (full_2 + 1 ))) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (0 < spare)) (PreH39 : (1 <= full_2)) (PreH40 : (full_2 < available)) (PreH41 : (0 <= bit)) (PreH42 : (bit <= spare)) (PreH43 : (1 <= high)) (PreH44 : (high <= (available + 1 ))) (PreH45 : (high = (Z.pow (2) (bit)))) (PreH46 : ((@Forall Z) (Z.le (0)) result )) (PreH47 : ((@Forall Z) (Z.ge (999999)) result )) (PreH48 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows inhabitant))) )) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_4 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (bit >= spare)) (PreH18 : (1 <= k)) (PreH19 : (k <= 9)) (PreH20 : (1 <= w)) (PreH21 : (w <= 30000)) (PreH22 : (radix = (available + 1 ))) (PreH23 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH24 : (1 <= available)) (PreH25 : (available <= 511)) (PreH26 : (full_2 = (w ÷ k ))) (PreH27 : (0 <= full_2)) (PreH28 : (full_2 <= 30000)) (PreH29 : (spare = (w % ( k ) ))) (PreH30 : (0 <= spare)) (PreH31 : (spare < k)) (PreH32 : (0 <= limit)) (PreH33 : (limit <= available)) (PreH34 : (full_2 < available)) (PreH35 : (spare > 0)) (PreH36 : (limit = (full_2 + 1 ))) (PreH37 : (P1066BinomialPrefix available limit rows )) (PreH38 : (0 < spare)) (PreH39 : (1 <= full_2)) (PreH40 : (full_2 < available)) (PreH41 : (0 <= bit)) (PreH42 : (bit <= spare)) (PreH43 : (1 <= high)) (PreH44 : (high <= (available + 1 ))) (PreH45 : (high = (Z.pow (2) (bit)))) (PreH46 : ((@Forall Z) (Z.le (0)) result )) (PreH47 : ((@Forall Z) (Z.ge (999999)) result )) (PreH48 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_11_aux :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z)  `(Inhabited (@list Z)) (PreH1 : (bit >= spare)) (PreH2 : (1 <= k)) (PreH3 : (k <= 9)) (PreH4 : (1 <= w)) (PreH5 : (w <= 30000)) (PreH6 : (radix = (available + 1 ))) (PreH7 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH8 : (1 <= available)) (PreH9 : (available <= 511)) (PreH10 : (full_2 = (w ÷ k ))) (PreH11 : (0 <= full_2)) (PreH12 : (full_2 <= 30000)) (PreH13 : (spare = (w % ( k ) ))) (PreH14 : (0 <= spare)) (PreH15 : (spare < k)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= available)) (PreH18 : (full_2 < available)) (PreH19 : (spare > 0)) (PreH20 : (limit = (full_2 + 1 ))) (PreH21 : (P1066BinomialPrefix available limit rows )) (PreH22 : (0 < spare)) (PreH23 : (1 <= full_2)) (PreH24 : (full_2 < available)) (PreH25 : (0 <= bit)) (PreH26 : (bit <= spare)) (PreH27 : (1 <= high)) (PreH28 : (high <= (available + 1 ))) (PreH29 : (high = (Z.pow (2) (bit)))) (PreH30 : ((@Forall Z) (Z.le (0)) result )) (PreH31 : ((@Forall Z) (Z.ge (999999)) result )) (PreH32 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= (full_2 + 1 )) ”
  &&  “ ((full_2 + 1 ) < 512) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (full_2 + 1 ) rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (full_2 + 1 ) rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (bit >= spare) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (0 < spare) ”
  &&  “ (1 <= full_2) ”
  &&  “ (full_2 < available) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit <= spare) ”
  &&  “ (1 <= high) ”
  &&  “ (high <= (available + 1 )) ”
  &&  “ (high = (Z.pow (2) (bit))) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 )))) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
.

Definition count_increasing_radix_numbers_partial_solve_wit_11 := count_increasing_radix_numbers_partial_solve_wit_11_pure -> count_increasing_radix_numbers_partial_solve_wit_11_aux.

Definition count_increasing_radix_numbers_partial_solve_wit_12 :=
forall (extra: (@list (@list Z))) (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH2 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH3 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH4 : (bit >= spare)) (PreH5 : (1 <= k)) (PreH6 : (k <= 9)) (PreH7 : (1 <= w)) (PreH8 : (w <= 30000)) (PreH9 : (radix = (available + 1 ))) (PreH10 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH11 : (1 <= available)) (PreH12 : (available <= 511)) (PreH13 : (full_2 = (w ÷ k ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 30000)) (PreH16 : (spare = (w % ( k ) ))) (PreH17 : (0 <= spare)) (PreH18 : (spare < k)) (PreH19 : (0 <= limit)) (PreH20 : (limit <= available)) (PreH21 : (full_2 < available)) (PreH22 : (spare > 0)) (PreH23 : (limit = (full_2 + 1 ))) (PreH24 : (P1066BinomialPrefix available limit rows )) (PreH25 : (0 < spare)) (PreH26 : (1 <= full_2)) (PreH27 : (full_2 < available)) (PreH28 : (0 <= bit)) (PreH29 : (bit <= spare)) (PreH30 : (1 <= high)) (PreH31 : (high <= (available + 1 ))) (PreH32 : (high = (Z.pow (2) (bit)))) (PreH33 : ((@Forall Z) (Z.le (0)) result )) (PreH34 : ((@Forall Z) (Z.ge (999999)) result )) (PreH35 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 extra )
|--
  “ (0 <= ((available - high ) + 1 )) ”
  &&  “ (((available - high ) + 1 ) <= 511) ”
  &&  “ (0 <= (full_2 + 1 )) ”
  &&  “ ((full_2 + 1 ) <= 511) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) )) ”
  &&  “ (bit >= spare) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (0 < spare) ”
  &&  “ (1 <= full_2) ”
  &&  “ (full_2 < available) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit <= spare) ”
  &&  “ (1 <= high) ”
  &&  “ (high <= (available + 1 )) ”
  &&  “ (high = (Z.pow (2) (bit))) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 )))) ”
  &&  (IntArray2.full restricted 512 27 extra )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
.

Definition count_increasing_radix_numbers_partial_solve_wit_13_pure :=
(
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH2 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH3 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH4 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH5 : (bit >= spare)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (0 < spare)) (PreH27 : (1 <= full_2)) (PreH28 : (full_2 < available)) (PreH29 : (0 <= bit)) (PreH30 : (bit <= spare)) (PreH31 : (1 <= high)) (PreH32 : (high <= (available + 1 ))) (PreH33 : (high = (Z.pow (2) (bit)))) (PreH34 : ((@Forall Z) (Z.le (0)) result )) (PreH35 : ((@Forall Z) (Z.ge (999999)) result )) (PreH36 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows_2 inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (0 <= ((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows_2 inhabitant))) )) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth ((w ÷ k ) + 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth ((w ÷ k ) + 1 ) rows_2 inhabitant) ) ”
) \/
(
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH19 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH20 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH21 : (bit >= spare)) (PreH22 : (1 <= k)) (PreH23 : (k <= 9)) (PreH24 : (1 <= w)) (PreH25 : (w <= 30000)) (PreH26 : (radix = (available + 1 ))) (PreH27 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH28 : (1 <= available)) (PreH29 : (available <= 511)) (PreH30 : (full_2 = (w ÷ k ))) (PreH31 : (0 <= full_2)) (PreH32 : (full_2 <= 30000)) (PreH33 : (spare = (w % ( k ) ))) (PreH34 : (0 <= spare)) (PreH35 : (spare < k)) (PreH36 : (0 <= limit)) (PreH37 : (limit <= available)) (PreH38 : (full_2 < available)) (PreH39 : (spare > 0)) (PreH40 : (limit = (full_2 + 1 ))) (PreH41 : (P1066BinomialPrefix available limit rows )) (PreH42 : (0 < spare)) (PreH43 : (1 <= full_2)) (PreH44 : (full_2 < available)) (PreH45 : (0 <= bit)) (PreH46 : (bit <= spare)) (PreH47 : (1 <= high)) (PreH48 : (high <= (available + 1 ))) (PreH49 : (high = (Z.pow (2) (bit)))) (PreH50 : ((@Forall Z) (Z.le (0)) result )) (PreH51 : ((@Forall Z) (Z.ge (999999)) result )) (PreH52 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((@Forall Z) (Z.le (0)) (Znth ((w ÷ k ) + 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth ((w ÷ k ) + 1 ) rows_2 inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows_2 inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows_2 inhabitant))) ) < (Z.pow (1000000) (27))) ”
).

Definition count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_1 :=
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH19 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH20 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH21 : (bit >= spare)) (PreH22 : (1 <= k)) (PreH23 : (k <= 9)) (PreH24 : (1 <= w)) (PreH25 : (w <= 30000)) (PreH26 : (radix = (available + 1 ))) (PreH27 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH28 : (1 <= available)) (PreH29 : (available <= 511)) (PreH30 : (full_2 = (w ÷ k ))) (PreH31 : (0 <= full_2)) (PreH32 : (full_2 <= 30000)) (PreH33 : (spare = (w % ( k ) ))) (PreH34 : (0 <= spare)) (PreH35 : (spare < k)) (PreH36 : (0 <= limit)) (PreH37 : (limit <= available)) (PreH38 : (full_2 < available)) (PreH39 : (spare > 0)) (PreH40 : (limit = (full_2 + 1 ))) (PreH41 : (P1066BinomialPrefix available limit rows )) (PreH42 : (0 < spare)) (PreH43 : (1 <= full_2)) (PreH44 : (full_2 < available)) (PreH45 : (0 <= bit)) (PreH46 : (bit <= spare)) (PreH47 : (1 <= high)) (PreH48 : (high <= (available + 1 ))) (PreH49 : (high = (Z.pow (2) (bit)))) (PreH50 : ((@Forall Z) (Z.le (0)) result )) (PreH51 : ((@Forall Z) (Z.ge (999999)) result )) (PreH52 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((@Forall Z) (Z.le (0)) (Znth ((w ÷ k ) + 1 ) rows_2 inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_2 :=
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH19 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH20 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH21 : (bit >= spare)) (PreH22 : (1 <= k)) (PreH23 : (k <= 9)) (PreH24 : (1 <= w)) (PreH25 : (w <= 30000)) (PreH26 : (radix = (available + 1 ))) (PreH27 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH28 : (1 <= available)) (PreH29 : (available <= 511)) (PreH30 : (full_2 = (w ÷ k ))) (PreH31 : (0 <= full_2)) (PreH32 : (full_2 <= 30000)) (PreH33 : (spare = (w % ( k ) ))) (PreH34 : (0 <= spare)) (PreH35 : (spare < k)) (PreH36 : (0 <= limit)) (PreH37 : (limit <= available)) (PreH38 : (full_2 < available)) (PreH39 : (spare > 0)) (PreH40 : (limit = (full_2 + 1 ))) (PreH41 : (P1066BinomialPrefix available limit rows )) (PreH42 : (0 < spare)) (PreH43 : (1 <= full_2)) (PreH44 : (full_2 < available)) (PreH45 : (0 <= bit)) (PreH46 : (bit <= spare)) (PreH47 : (1 <= high)) (PreH48 : (high <= (available + 1 ))) (PreH49 : (high = (Z.pow (2) (bit)))) (PreH50 : ((@Forall Z) (Z.le (0)) result )) (PreH51 : ((@Forall Z) (Z.ge (999999)) result )) (PreH52 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((@Forall Z) (Z.ge (999999)) (Znth ((w ÷ k ) + 1 ) rows_2 inhabitant) ) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_3 :=
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH19 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH20 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH21 : (bit >= spare)) (PreH22 : (1 <= k)) (PreH23 : (k <= 9)) (PreH24 : (1 <= w)) (PreH25 : (w <= 30000)) (PreH26 : (radix = (available + 1 ))) (PreH27 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH28 : (1 <= available)) (PreH29 : (available <= 511)) (PreH30 : (full_2 = (w ÷ k ))) (PreH31 : (0 <= full_2)) (PreH32 : (full_2 <= 30000)) (PreH33 : (spare = (w % ( k ) ))) (PreH34 : (0 <= spare)) (PreH35 : (spare < k)) (PreH36 : (0 <= limit)) (PreH37 : (limit <= available)) (PreH38 : (full_2 < available)) (PreH39 : (spare > 0)) (PreH40 : (limit = (full_2 + 1 ))) (PreH41 : (P1066BinomialPrefix available limit rows )) (PreH42 : (0 < spare)) (PreH43 : (1 <= full_2)) (PreH44 : (full_2 < available)) (PreH45 : (0 <= bit)) (PreH46 : (bit <= spare)) (PreH47 : (1 <= high)) (PreH48 : (high <= (available + 1 ))) (PreH49 : (high = (Z.pow (2) (bit)))) (PreH50 : ((@Forall Z) (Z.le (0)) result )) (PreH51 : ((@Forall Z) (Z.ge (999999)) result )) (PreH52 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (0 <= ((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows_2 inhabitant))) )) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_4 :=
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (high <= INT_MAX)) (PreH2 : (limit <= INT_MAX)) (PreH3 : (spare <= INT_MAX)) (PreH4 : (full_2 <= INT_MAX)) (PreH5 : (available <= INT_MAX)) (PreH6 : (radix <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (high >= INT_MIN)) (PreH10 : (limit >= INT_MIN)) (PreH11 : (spare >= INT_MIN)) (PreH12 : (full_2 >= INT_MIN)) (PreH13 : (available >= INT_MIN)) (PreH14 : (radix >= INT_MIN)) (PreH15 : (w >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH19 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH20 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH21 : (bit >= spare)) (PreH22 : (1 <= k)) (PreH23 : (k <= 9)) (PreH24 : (1 <= w)) (PreH25 : (w <= 30000)) (PreH26 : (radix = (available + 1 ))) (PreH27 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH28 : (1 <= available)) (PreH29 : (available <= 511)) (PreH30 : (full_2 = (w ÷ k ))) (PreH31 : (0 <= full_2)) (PreH32 : (full_2 <= 30000)) (PreH33 : (spare = (w % ( k ) ))) (PreH34 : (0 <= spare)) (PreH35 : (spare < k)) (PreH36 : (0 <= limit)) (PreH37 : (limit <= available)) (PreH38 : (full_2 < available)) (PreH39 : (spare > 0)) (PreH40 : (limit = (full_2 + 1 ))) (PreH41 : (P1066BinomialPrefix available limit rows )) (PreH42 : (0 < spare)) (PreH43 : (1 <= full_2)) (PreH44 : (full_2 < available)) (PreH45 : (0 <= bit)) (PreH46 : (bit <= spare)) (PreH47 : (1 <= high)) (PreH48 : (high <= (available + 1 ))) (PreH49 : (high = (Z.pow (2) (bit)))) (PreH50 : ((@Forall Z) (Z.le (0)) result )) (PreH51 : ((@Forall Z) (Z.ge (999999)) result )) (PreH52 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "answer" ) )) # Ptr  |-> answer)
  **  ((( &( "choose" ) )) # Ptr  |-> choose)
  **  ((( &( "restricted" ) )) # Ptr  |-> restricted)
  **  ((( &( "radix" ) )) # Int  |-> radix)
  **  ((( &( "available" ) )) # Int  |-> available)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "spare" ) )) # Int  |-> spare)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth ((w ÷ k ) + 1 ) rows_2 inhabitant))) ) < (Z.pow (1000000) (27))) ”
.

Definition count_increasing_radix_numbers_partial_solve_wit_13_aux :=
forall (k: Z) (w: Z) (answer: Z) (choose: Z) (restricted: Z) (result: (@list Z)) (rows: (@list (@list Z))) (radix: Z) (available: Z) (full_2: Z) (spare: Z) (limit: Z) (bit: Z) (high: Z) (result_2: (@list Z)) (rows_2: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 )) (PreH2 : ((@Forall Z) (Z.le (0)) result_2 )) (PreH3 : ((@Forall Z) (Z.ge (999999)) result_2 )) (PreH4 : ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) ))) (PreH5 : (bit >= spare)) (PreH6 : (1 <= k)) (PreH7 : (k <= 9)) (PreH8 : (1 <= w)) (PreH9 : (w <= 30000)) (PreH10 : (radix = (available + 1 ))) (PreH11 : (available = ((Z.pow (2) (k)) - 1 ))) (PreH12 : (1 <= available)) (PreH13 : (available <= 511)) (PreH14 : (full_2 = (w ÷ k ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 30000)) (PreH17 : (spare = (w % ( k ) ))) (PreH18 : (0 <= spare)) (PreH19 : (spare < k)) (PreH20 : (0 <= limit)) (PreH21 : (limit <= available)) (PreH22 : (full_2 < available)) (PreH23 : (spare > 0)) (PreH24 : (limit = (full_2 + 1 ))) (PreH25 : (P1066BinomialPrefix available limit rows )) (PreH26 : (0 < spare)) (PreH27 : (1 <= full_2)) (PreH28 : (full_2 < available)) (PreH29 : (0 <= bit)) (PreH30 : (bit <= spare)) (PreH31 : (1 <= high)) (PreH32 : (high <= (available + 1 ))) (PreH33 : (high = (Z.pow (2) (bit)))) (PreH34 : ((@Forall Z) (Z.le (0)) result )) (PreH35 : ((@Forall Z) (Z.ge (999999)) result )) (PreH36 : ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 ))))),
  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full choose 512 27 rows )
|--
  “ (0 <= (full_2 + 1 )) ”
  &&  “ ((full_2 + 1 ) < 512) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth (full_2 + 1 ) rows_2 inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth (full_2 + 1 ) rows_2 inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth (full_2 + 1 ) rows_2 inhabitant))) )) ”
  &&  “ (((P1066LimbValue (result_2)) - (P1066LimbValue ((Znth (full_2 + 1 ) rows_2 inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  “ (P1066BinomialPrefix ((available - high ) + 1 ) (full_2 + 1 ) rows_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) result_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result_2 ) ”
  &&  “ ((P1066LimbValue (result_2)) = ((P1066LimbValue (result)) + (P1066LimbValue ((Znth (full_2 + 1 ) rows inhabitant))) )) ”
  &&  “ (bit >= spare) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  “ (radix = (available + 1 )) ”
  &&  “ (available = ((Z.pow (2) (k)) - 1 )) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (full_2 = (w ÷ k )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 30000) ”
  &&  “ (spare = (w % ( k ) )) ”
  &&  “ (0 <= spare) ”
  &&  “ (spare < k) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= available) ”
  &&  “ (full_2 < available) ”
  &&  “ (spare > 0) ”
  &&  “ (limit = (full_2 + 1 )) ”
  &&  “ (P1066BinomialPrefix available limit rows ) ”
  &&  “ (0 < spare) ”
  &&  “ (1 <= full_2) ”
  &&  “ (full_2 < available) ”
  &&  “ (0 <= bit) ”
  &&  “ (bit <= spare) ”
  &&  “ (1 <= high) ”
  &&  “ (high <= (available + 1 )) ”
  &&  “ (high = (Z.pow (2) (bit))) ”
  &&  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = (P1066FullLengths (available) ((full_2 + 1 )))) ”
  &&  (IntArray.full answer 27 result_2 )
  **  (IntArray2.full restricted 512 27 rows_2 )
  **  (IntArray2.full choose 512 27 rows )
.

Definition count_increasing_radix_numbers_partial_solve_wit_13 := count_increasing_radix_numbers_partial_solve_wit_13_pure -> count_increasing_radix_numbers_partial_solve_wit_13_aux.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_build_binomial_row_safety_wit_1 : build_binomial_row_safety_wit_1.
Axiom proof_of_build_binomial_row_safety_wit_2 : build_binomial_row_safety_wit_2.
Axiom proof_of_build_binomial_row_safety_wit_3 : build_binomial_row_safety_wit_3.
Axiom proof_of_build_binomial_row_safety_wit_4 : build_binomial_row_safety_wit_4.
Axiom proof_of_build_binomial_row_safety_wit_5 : build_binomial_row_safety_wit_5.
Axiom proof_of_build_binomial_row_safety_wit_6 : build_binomial_row_safety_wit_6.
Axiom proof_of_build_binomial_row_safety_wit_7 : build_binomial_row_safety_wit_7.
Axiom proof_of_build_binomial_row_safety_wit_8 : build_binomial_row_safety_wit_8.
Axiom proof_of_build_binomial_row_safety_wit_9 : build_binomial_row_safety_wit_9.
Axiom proof_of_build_binomial_row_safety_wit_10 : build_binomial_row_safety_wit_10.
Axiom proof_of_build_binomial_row_safety_wit_11 : build_binomial_row_safety_wit_11.
Axiom proof_of_build_binomial_row_safety_wit_12 : build_binomial_row_safety_wit_12.
Axiom proof_of_build_binomial_row_safety_wit_13 : build_binomial_row_safety_wit_13.
Axiom proof_of_build_binomial_row_safety_wit_14 : build_binomial_row_safety_wit_14.
Axiom proof_of_build_binomial_row_safety_wit_15 : build_binomial_row_safety_wit_15.
Axiom proof_of_build_binomial_row_safety_wit_16 : build_binomial_row_safety_wit_16.
Axiom proof_of_build_binomial_row_safety_wit_17 : build_binomial_row_safety_wit_17.
Axiom proof_of_build_binomial_row_safety_wit_18 : build_binomial_row_safety_wit_18.
Axiom proof_of_build_binomial_row_safety_wit_19 : build_binomial_row_safety_wit_19.
Axiom proof_of_build_binomial_row_safety_wit_20 : build_binomial_row_safety_wit_20.
Axiom proof_of_build_binomial_row_safety_wit_21 : build_binomial_row_safety_wit_21.
Axiom proof_of_build_binomial_row_safety_wit_22 : build_binomial_row_safety_wit_22.
Axiom proof_of_build_binomial_row_safety_wit_23 : build_binomial_row_safety_wit_23.
Axiom proof_of_build_binomial_row_safety_wit_24 : build_binomial_row_safety_wit_24.
Axiom proof_of_build_binomial_row_safety_wit_25 : build_binomial_row_safety_wit_25.
Axiom proof_of_build_binomial_row_safety_wit_26 : build_binomial_row_safety_wit_26.
Axiom proof_of_build_binomial_row_safety_wit_27 : build_binomial_row_safety_wit_27.
Axiom proof_of_build_binomial_row_safety_wit_28 : build_binomial_row_safety_wit_28.
Axiom proof_of_build_binomial_row_safety_wit_29 : build_binomial_row_safety_wit_29.
Axiom proof_of_build_binomial_row_safety_wit_30 : build_binomial_row_safety_wit_30.
Axiom proof_of_build_binomial_row_safety_wit_31 : build_binomial_row_safety_wit_31.
Axiom proof_of_build_binomial_row_safety_wit_32 : build_binomial_row_safety_wit_32.
Axiom proof_of_build_binomial_row_safety_wit_33 : build_binomial_row_safety_wit_33.
Axiom proof_of_build_binomial_row_safety_wit_34 : build_binomial_row_safety_wit_34.
Axiom proof_of_build_binomial_row_safety_wit_35 : build_binomial_row_safety_wit_35.
Axiom proof_of_build_binomial_row_safety_wit_36 : build_binomial_row_safety_wit_36.
Axiom proof_of_build_binomial_row_safety_wit_37 : build_binomial_row_safety_wit_37.
Axiom proof_of_build_binomial_row_safety_wit_38 : build_binomial_row_safety_wit_38.
Axiom proof_of_build_binomial_row_safety_wit_39 : build_binomial_row_safety_wit_39.
Axiom proof_of_build_binomial_row_safety_wit_40 : build_binomial_row_safety_wit_40.
Axiom proof_of_build_binomial_row_safety_wit_41 : build_binomial_row_safety_wit_41.
Axiom proof_of_build_binomial_row_safety_wit_42 : build_binomial_row_safety_wit_42.
Axiom proof_of_build_binomial_row_safety_wit_43 : build_binomial_row_safety_wit_43.
Axiom proof_of_build_binomial_row_safety_wit_44 : build_binomial_row_safety_wit_44.
Axiom proof_of_build_binomial_row_safety_wit_45 : build_binomial_row_safety_wit_45.
Axiom proof_of_build_binomial_row_safety_wit_46 : build_binomial_row_safety_wit_46.
Axiom proof_of_build_binomial_row_safety_wit_47 : build_binomial_row_safety_wit_47.
Axiom proof_of_build_binomial_row_safety_wit_48 : build_binomial_row_safety_wit_48.
Axiom proof_of_build_binomial_row_safety_wit_49 : build_binomial_row_safety_wit_49.
Axiom proof_of_build_binomial_row_safety_wit_50 : build_binomial_row_safety_wit_50.
Axiom proof_of_build_binomial_row_safety_wit_51 : build_binomial_row_safety_wit_51.
Axiom proof_of_build_binomial_row_safety_wit_52 : build_binomial_row_safety_wit_52.
Axiom proof_of_build_binomial_row_safety_wit_53 : build_binomial_row_safety_wit_53.
Axiom proof_of_build_binomial_row_safety_wit_54 : build_binomial_row_safety_wit_54.
Axiom proof_of_build_binomial_row_safety_wit_55 : build_binomial_row_safety_wit_55.
Axiom proof_of_build_binomial_row_safety_wit_56 : build_binomial_row_safety_wit_56.
Axiom proof_of_build_binomial_row_safety_wit_57 : build_binomial_row_safety_wit_57.
Axiom proof_of_build_binomial_row_safety_wit_58 : build_binomial_row_safety_wit_58.
Axiom proof_of_build_binomial_row_safety_wit_59 : build_binomial_row_safety_wit_59.
Axiom proof_of_build_binomial_row_safety_wit_60 : build_binomial_row_safety_wit_60.
Axiom proof_of_build_binomial_row_safety_wit_61 : build_binomial_row_safety_wit_61.
Axiom proof_of_build_binomial_row_safety_wit_62 : build_binomial_row_safety_wit_62.
Axiom proof_of_build_binomial_row_safety_wit_63 : build_binomial_row_safety_wit_63.
Axiom proof_of_build_binomial_row_safety_wit_64 : build_binomial_row_safety_wit_64.
Axiom proof_of_build_binomial_row_safety_wit_65 : build_binomial_row_safety_wit_65.
Axiom proof_of_build_binomial_row_entail_wit_1 : build_binomial_row_entail_wit_1.
Axiom proof_of_build_binomial_row_entail_wit_2 : build_binomial_row_entail_wit_2.
Axiom proof_of_build_binomial_row_entail_wit_3 : build_binomial_row_entail_wit_3.
Axiom proof_of_build_binomial_row_entail_wit_4_1 : build_binomial_row_entail_wit_4_1.
Axiom proof_of_build_binomial_row_entail_wit_4_2 : build_binomial_row_entail_wit_4_2.
Axiom proof_of_build_binomial_row_entail_wit_5_1 : build_binomial_row_entail_wit_5_1.
Axiom proof_of_build_binomial_row_entail_wit_5_2 : build_binomial_row_entail_wit_5_2.
Axiom proof_of_build_binomial_row_entail_wit_6_1 : build_binomial_row_entail_wit_6_1.
Axiom proof_of_build_binomial_row_entail_wit_6_2 : build_binomial_row_entail_wit_6_2.
Axiom proof_of_build_binomial_row_entail_wit_7_1 : build_binomial_row_entail_wit_7_1.
Axiom proof_of_build_binomial_row_entail_wit_7_2 : build_binomial_row_entail_wit_7_2.
Axiom proof_of_build_binomial_row_entail_wit_8_1 : build_binomial_row_entail_wit_8_1.
Axiom proof_of_build_binomial_row_entail_wit_8_2 : build_binomial_row_entail_wit_8_2.
Axiom proof_of_build_binomial_row_return_wit_1 : build_binomial_row_return_wit_1.
Axiom proof_of_build_binomial_row_partial_solve_wit_1 : build_binomial_row_partial_solve_wit_1.
Axiom proof_of_build_binomial_row_partial_solve_wit_2 : build_binomial_row_partial_solve_wit_2.
Axiom proof_of_build_binomial_row_partial_solve_wit_3 : build_binomial_row_partial_solve_wit_3.
Axiom proof_of_build_binomial_row_partial_solve_wit_4 : build_binomial_row_partial_solve_wit_4.
Axiom proof_of_build_binomial_row_partial_solve_wit_5 : build_binomial_row_partial_solve_wit_5.
Axiom proof_of_build_binomial_row_partial_solve_wit_6 : build_binomial_row_partial_solve_wit_6.
Axiom proof_of_build_binomial_row_partial_solve_wit_7 : build_binomial_row_partial_solve_wit_7.
Axiom proof_of_build_binomial_row_partial_solve_wit_8 : build_binomial_row_partial_solve_wit_8.
Axiom proof_of_build_binomial_row_partial_solve_wit_9 : build_binomial_row_partial_solve_wit_9.
Axiom proof_of_build_binomial_row_partial_solve_wit_10 : build_binomial_row_partial_solve_wit_10.
Axiom proof_of_add_binomial_safety_wit_1 : add_binomial_safety_wit_1.
Axiom proof_of_add_binomial_safety_wit_2 : add_binomial_safety_wit_2.
Axiom proof_of_add_binomial_safety_wit_3 : add_binomial_safety_wit_3.
Axiom proof_of_add_binomial_safety_wit_4 : add_binomial_safety_wit_4.
Axiom proof_of_add_binomial_safety_wit_5 : add_binomial_safety_wit_5.
Axiom proof_of_add_binomial_safety_wit_6 : add_binomial_safety_wit_6.
Axiom proof_of_add_binomial_safety_wit_7 : add_binomial_safety_wit_7.
Axiom proof_of_add_binomial_safety_wit_8 : add_binomial_safety_wit_8.
Axiom proof_of_add_binomial_safety_wit_9 : add_binomial_safety_wit_9.
Axiom proof_of_add_binomial_safety_wit_10 : add_binomial_safety_wit_10.
Axiom proof_of_add_binomial_safety_wit_11 : add_binomial_safety_wit_11.
Axiom proof_of_add_binomial_entail_wit_1 : add_binomial_entail_wit_1.
Axiom proof_of_add_binomial_entail_wit_2 : add_binomial_entail_wit_2.
Axiom proof_of_add_binomial_return_wit_1 : add_binomial_return_wit_1.
Axiom proof_of_add_binomial_partial_solve_wit_1 : add_binomial_partial_solve_wit_1.
Axiom proof_of_add_binomial_partial_solve_wit_2 : add_binomial_partial_solve_wit_2.
Axiom proof_of_add_binomial_partial_solve_wit_3 : add_binomial_partial_solve_wit_3.
Axiom proof_of_subtract_binomial_safety_wit_1 : subtract_binomial_safety_wit_1.
Axiom proof_of_subtract_binomial_safety_wit_2 : subtract_binomial_safety_wit_2.
Axiom proof_of_subtract_binomial_safety_wit_3 : subtract_binomial_safety_wit_3.
Axiom proof_of_subtract_binomial_safety_wit_4 : subtract_binomial_safety_wit_4.
Axiom proof_of_subtract_binomial_safety_wit_5 : subtract_binomial_safety_wit_5.
Axiom proof_of_subtract_binomial_safety_wit_6 : subtract_binomial_safety_wit_6.
Axiom proof_of_subtract_binomial_safety_wit_7 : subtract_binomial_safety_wit_7.
Axiom proof_of_subtract_binomial_safety_wit_8 : subtract_binomial_safety_wit_8.
Axiom proof_of_subtract_binomial_safety_wit_9 : subtract_binomial_safety_wit_9.
Axiom proof_of_subtract_binomial_safety_wit_10 : subtract_binomial_safety_wit_10.
Axiom proof_of_subtract_binomial_safety_wit_11 : subtract_binomial_safety_wit_11.
Axiom proof_of_subtract_binomial_safety_wit_12 : subtract_binomial_safety_wit_12.
Axiom proof_of_subtract_binomial_safety_wit_13 : subtract_binomial_safety_wit_13.
Axiom proof_of_subtract_binomial_safety_wit_14 : subtract_binomial_safety_wit_14.
Axiom proof_of_subtract_binomial_entail_wit_1 : subtract_binomial_entail_wit_1.
Axiom proof_of_subtract_binomial_entail_wit_2_1 : subtract_binomial_entail_wit_2_1.
Axiom proof_of_subtract_binomial_entail_wit_2_2 : subtract_binomial_entail_wit_2_2.
Axiom proof_of_subtract_binomial_return_wit_1 : subtract_binomial_return_wit_1.
Axiom proof_of_subtract_binomial_partial_solve_wit_1 : subtract_binomial_partial_solve_wit_1.
Axiom proof_of_subtract_binomial_partial_solve_wit_2 : subtract_binomial_partial_solve_wit_2.
Axiom proof_of_subtract_binomial_partial_solve_wit_3 : subtract_binomial_partial_solve_wit_3.
Axiom proof_of_subtract_binomial_partial_solve_wit_4 : subtract_binomial_partial_solve_wit_4.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_1 : count_increasing_radix_numbers_safety_wit_1.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_2 : count_increasing_radix_numbers_safety_wit_2.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_3 : count_increasing_radix_numbers_safety_wit_3.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_4 : count_increasing_radix_numbers_safety_wit_4.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_5 : count_increasing_radix_numbers_safety_wit_5.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_6 : count_increasing_radix_numbers_safety_wit_6.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_7 : count_increasing_radix_numbers_safety_wit_7.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_8 : count_increasing_radix_numbers_safety_wit_8.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_9 : count_increasing_radix_numbers_safety_wit_9.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_10 : count_increasing_radix_numbers_safety_wit_10.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_11 : count_increasing_radix_numbers_safety_wit_11.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_12 : count_increasing_radix_numbers_safety_wit_12.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_13 : count_increasing_radix_numbers_safety_wit_13.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_14 : count_increasing_radix_numbers_safety_wit_14.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_15 : count_increasing_radix_numbers_safety_wit_15.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_16 : count_increasing_radix_numbers_safety_wit_16.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_17 : count_increasing_radix_numbers_safety_wit_17.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_18 : count_increasing_radix_numbers_safety_wit_18.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_19 : count_increasing_radix_numbers_safety_wit_19.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_20 : count_increasing_radix_numbers_safety_wit_20.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_21 : count_increasing_radix_numbers_safety_wit_21.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_22 : count_increasing_radix_numbers_safety_wit_22.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_23 : count_increasing_radix_numbers_safety_wit_23.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_24 : count_increasing_radix_numbers_safety_wit_24.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_25 : count_increasing_radix_numbers_safety_wit_25.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_26 : count_increasing_radix_numbers_safety_wit_26.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_27 : count_increasing_radix_numbers_safety_wit_27.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_28 : count_increasing_radix_numbers_safety_wit_28.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_29 : count_increasing_radix_numbers_safety_wit_29.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_30 : count_increasing_radix_numbers_safety_wit_30.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_31 : count_increasing_radix_numbers_safety_wit_31.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_32 : count_increasing_radix_numbers_safety_wit_32.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_33 : count_increasing_radix_numbers_safety_wit_33.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_34 : count_increasing_radix_numbers_safety_wit_34.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_35 : count_increasing_radix_numbers_safety_wit_35.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_36 : count_increasing_radix_numbers_safety_wit_36.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_37 : count_increasing_radix_numbers_safety_wit_37.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_38 : count_increasing_radix_numbers_safety_wit_38.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_39 : count_increasing_radix_numbers_safety_wit_39.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_40 : count_increasing_radix_numbers_safety_wit_40.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_41 : count_increasing_radix_numbers_safety_wit_41.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_42 : count_increasing_radix_numbers_safety_wit_42.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_43 : count_increasing_radix_numbers_safety_wit_43.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_44 : count_increasing_radix_numbers_safety_wit_44.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_45 : count_increasing_radix_numbers_safety_wit_45.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_46 : count_increasing_radix_numbers_safety_wit_46.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_47 : count_increasing_radix_numbers_safety_wit_47.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_48 : count_increasing_radix_numbers_safety_wit_48.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_49 : count_increasing_radix_numbers_safety_wit_49.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_50 : count_increasing_radix_numbers_safety_wit_50.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_51 : count_increasing_radix_numbers_safety_wit_51.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_52 : count_increasing_radix_numbers_safety_wit_52.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_53 : count_increasing_radix_numbers_safety_wit_53.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_54 : count_increasing_radix_numbers_safety_wit_54.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_55 : count_increasing_radix_numbers_safety_wit_55.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_56 : count_increasing_radix_numbers_safety_wit_56.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_57 : count_increasing_radix_numbers_safety_wit_57.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_58 : count_increasing_radix_numbers_safety_wit_58.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_59 : count_increasing_radix_numbers_safety_wit_59.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_60 : count_increasing_radix_numbers_safety_wit_60.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_61 : count_increasing_radix_numbers_safety_wit_61.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_62 : count_increasing_radix_numbers_safety_wit_62.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_63 : count_increasing_radix_numbers_safety_wit_63.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_64 : count_increasing_radix_numbers_safety_wit_64.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_65 : count_increasing_radix_numbers_safety_wit_65.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_66 : count_increasing_radix_numbers_safety_wit_66.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_67 : count_increasing_radix_numbers_safety_wit_67.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_68 : count_increasing_radix_numbers_safety_wit_68.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_69 : count_increasing_radix_numbers_safety_wit_69.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_70 : count_increasing_radix_numbers_safety_wit_70.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_71 : count_increasing_radix_numbers_safety_wit_71.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_72 : count_increasing_radix_numbers_safety_wit_72.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_73 : count_increasing_radix_numbers_safety_wit_73.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_74 : count_increasing_radix_numbers_safety_wit_74.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_75 : count_increasing_radix_numbers_safety_wit_75.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_76 : count_increasing_radix_numbers_safety_wit_76.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_77 : count_increasing_radix_numbers_safety_wit_77.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_78 : count_increasing_radix_numbers_safety_wit_78.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_79 : count_increasing_radix_numbers_safety_wit_79.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_80 : count_increasing_radix_numbers_safety_wit_80.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_81 : count_increasing_radix_numbers_safety_wit_81.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_82 : count_increasing_radix_numbers_safety_wit_82.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_83 : count_increasing_radix_numbers_safety_wit_83.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_84 : count_increasing_radix_numbers_safety_wit_84.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_85 : count_increasing_radix_numbers_safety_wit_85.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_86 : count_increasing_radix_numbers_safety_wit_86.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_87 : count_increasing_radix_numbers_safety_wit_87.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_88 : count_increasing_radix_numbers_safety_wit_88.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_89 : count_increasing_radix_numbers_safety_wit_89.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_90 : count_increasing_radix_numbers_safety_wit_90.
Axiom proof_of_count_increasing_radix_numbers_safety_wit_91 : count_increasing_radix_numbers_safety_wit_91.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_1 : count_increasing_radix_numbers_entail_wit_1.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_2 : count_increasing_radix_numbers_entail_wit_2.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_3_1 : count_increasing_radix_numbers_entail_wit_3_1.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_3_2 : count_increasing_radix_numbers_entail_wit_3_2.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_3_3 : count_increasing_radix_numbers_entail_wit_3_3.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_3_4 : count_increasing_radix_numbers_entail_wit_3_4.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_4_1 : count_increasing_radix_numbers_entail_wit_4_1.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_4_2 : count_increasing_radix_numbers_entail_wit_4_2.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_4_3 : count_increasing_radix_numbers_entail_wit_4_3.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_5_1 : count_increasing_radix_numbers_entail_wit_5_1.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_5_2 : count_increasing_radix_numbers_entail_wit_5_2.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_5_3 : count_increasing_radix_numbers_entail_wit_5_3.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_6_1 : count_increasing_radix_numbers_entail_wit_6_1.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_6_2 : count_increasing_radix_numbers_entail_wit_6_2.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_6_3 : count_increasing_radix_numbers_entail_wit_6_3.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_7_1 : count_increasing_radix_numbers_entail_wit_7_1.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_7_2 : count_increasing_radix_numbers_entail_wit_7_2.
Axiom proof_of_count_increasing_radix_numbers_entail_wit_8 : count_increasing_radix_numbers_entail_wit_8.
Axiom proof_of_count_increasing_radix_numbers_return_wit_1 : count_increasing_radix_numbers_return_wit_1.
Axiom proof_of_count_increasing_radix_numbers_return_wit_2 : count_increasing_radix_numbers_return_wit_2.
Axiom proof_of_count_increasing_radix_numbers_return_wit_3 : count_increasing_radix_numbers_return_wit_3.
Axiom proof_of_count_increasing_radix_numbers_return_wit_4 : count_increasing_radix_numbers_return_wit_4.
Axiom proof_of_count_increasing_radix_numbers_return_wit_5 : count_increasing_radix_numbers_return_wit_5.
Axiom proof_of_count_increasing_radix_numbers_return_wit_6 : count_increasing_radix_numbers_return_wit_6.
Axiom proof_of_count_increasing_radix_numbers_return_wit_7 : count_increasing_radix_numbers_return_wit_7.
Axiom proof_of_count_increasing_radix_numbers_return_wit_8 : count_increasing_radix_numbers_return_wit_8.
Axiom proof_of_count_increasing_radix_numbers_return_wit_9 : count_increasing_radix_numbers_return_wit_9.
Axiom proof_of_count_increasing_radix_numbers_return_wit_10 : count_increasing_radix_numbers_return_wit_10.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_1 : count_increasing_radix_numbers_partial_solve_wit_1.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_2_pure : count_increasing_radix_numbers_partial_solve_wit_2_pure.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_2 : count_increasing_radix_numbers_partial_solve_wit_2.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_3 : count_increasing_radix_numbers_partial_solve_wit_3.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_4_pure : count_increasing_radix_numbers_partial_solve_wit_4_pure.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_4 : count_increasing_radix_numbers_partial_solve_wit_4.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_5 : count_increasing_radix_numbers_partial_solve_wit_5.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_6 : count_increasing_radix_numbers_partial_solve_wit_6.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_7 : count_increasing_radix_numbers_partial_solve_wit_7.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure : count_increasing_radix_numbers_partial_solve_wit_8_pure.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_8 : count_increasing_radix_numbers_partial_solve_wit_8.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure : count_increasing_radix_numbers_partial_solve_wit_9_pure.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_9 : count_increasing_radix_numbers_partial_solve_wit_9.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure : count_increasing_radix_numbers_partial_solve_wit_10_pure.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_10 : count_increasing_radix_numbers_partial_solve_wit_10.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure : count_increasing_radix_numbers_partial_solve_wit_11_pure.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_11 : count_increasing_radix_numbers_partial_solve_wit_11.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_12 : count_increasing_radix_numbers_partial_solve_wit_12.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure : count_increasing_radix_numbers_partial_solve_wit_13_pure.
Axiom proof_of_count_increasing_radix_numbers_partial_solve_wit_13 : count_increasing_radix_numbers_partial_solve_wit_13.

End VC_Correct.
