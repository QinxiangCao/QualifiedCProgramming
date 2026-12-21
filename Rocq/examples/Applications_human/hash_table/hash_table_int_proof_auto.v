From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_c_program.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_c_program_spec.
Import hash_table_int_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_int_lib.
Local Open Scope sac_scope.

Lemma proof_of_ht_int_round_trip_safety_wit_1 : ht_int_round_trip_safety_wit_1.
Proof. Admitted.

Lemma proof_of_ht_int_round_trip_safety_wit_2 : ht_int_round_trip_safety_wit_2.
Proof. Admitted.

Lemma proof_of_ht_int_round_trip_partial_solve_wit_1 : ht_int_round_trip_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_ht_int_round_trip_partial_solve_wit_2 : ht_int_round_trip_partial_solve_wit_2.
Proof. Admitted.

Lemma proof_of_ht_int_round_trip_partial_solve_wit_3 : ht_int_round_trip_partial_solve_wit_3.
Proof. Admitted.

