From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3951 Require Import p3951_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3951 Require Import p3951_c_program_spec.
Import p3951_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3951.p3951_lib.
Local Open Scope sac_scope.

(*----- Function largest_unpayable -----*)

Definition largest_unpayable_safety_wit_1 :=
forall (first: Z) (second: Z)  (PreH1 : (1 <= first)) (PreH2 : (first <= 1000000000)) (PreH3 : (1 <= second)) (PreH4 : (second <= 1000000000)) (PreH5 : (ValidCoins first second )),
  ((( &( "first" ) )) # Int64  |-> first)
  **  ((( &( "second" ) )) # Int64  |-> second)
|--
  “ ((((first * second ) - first ) - second ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((first * second ) - first ) - second )) ”
.

Definition largest_unpayable_safety_wit_2 :=
forall (first: Z) (second: Z)  (PreH1 : (1 <= first)) (PreH2 : (first <= 1000000000)) (PreH3 : (1 <= second)) (PreH4 : (second <= 1000000000)) (PreH5 : (ValidCoins first second )),
  ((( &( "first" ) )) # Int64  |-> first)
  **  ((( &( "second" ) )) # Int64  |-> second)
|--
  “ (((first * second ) - first ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((first * second ) - first )) ”
.

Definition largest_unpayable_safety_wit_3 :=
forall (first: Z) (second: Z)  (PreH1 : (1 <= first)) (PreH2 : (first <= 1000000000)) (PreH3 : (1 <= second)) (PreH4 : (second <= 1000000000)) (PreH5 : (ValidCoins first second )),
  ((( &( "first" ) )) # Int64  |-> first)
  **  ((( &( "second" ) )) # Int64  |-> second)
|--
  “ ((first * second ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (first * second )) ”
.

Definition largest_unpayable_return_wit_1 :=
(
forall (first: Z) (second: Z)  (PreH1 : (1 <= first)) (PreH2 : (first <= 1000000000)) (PreH3 : (1 <= second)) (PreH4 : (second <= 1000000000)) (PreH5 : (ValidCoins first second )),
  TT && emp 
|--
  “ (LargestUnpayable first second (((first * second ) - first ) - second ) ) ”
  &&  “ ((((first * second ) - first ) - second ) = (((first * second ) - first ) - second )) ”
  &&  emp
) \/
(
forall (first: Z) (second: Z)  (PreH1 : (1 <= first)) (PreH2 : (first <= 1000000000)) (PreH3 : (1 <= second)) (PreH4 : (second <= 1000000000)) (PreH5 : (ValidCoins first second )),
  TT && emp 
|--
  “ (LargestUnpayable first second (((first * second ) - first ) - second ) ) ”
  &&  emp
).

Definition largest_unpayable_return_wit_1_split_goal_1 :=
forall (first: Z) (second: Z)  (PreH1 : (1 <= first)) (PreH2 : (first <= 1000000000)) (PreH3 : (1 <= second)) (PreH4 : (second <= 1000000000)) (PreH5 : (ValidCoins first second )),
  (LargestUnpayable first second (((first * second ) - first ) - second ) )
.

Module Type VC_Correct.


Axiom proof_of_largest_unpayable_safety_wit_1 : largest_unpayable_safety_wit_1.
Axiom proof_of_largest_unpayable_safety_wit_2 : largest_unpayable_safety_wit_2.
Axiom proof_of_largest_unpayable_safety_wit_3 : largest_unpayable_safety_wit_3.
Axiom proof_of_largest_unpayable_return_wit_1 : largest_unpayable_return_wit_1.

End VC_Correct.
