From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_c_program_spec.
Import mpz_tdiv_r_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_tdiv_r -----*)

Definition mpz_tdiv_r_safety_wit_1_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_tdiv_r_safety_wit_2_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpz_tdiv_r_safety_wit_3_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_tdiv_r_safety_wit_4_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpz_tdiv_r_entail_wit_1_r_eq_n :=
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
) \/
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
).

Definition mpz_tdiv_r_entail_wit_1_r_eq_n_split_goal_spatial :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_tdiv_r_entail_wit_2_r_eq_n_read0 :=
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
) \/
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
).

Definition mpz_tdiv_r_entail_wit_2_r_eq_n_read0_split_goal_spatial :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_tdiv_r_entail_wit_3_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : (mpz_div_qr_ret_ok retval rv )) (PreH6 : (r = n)) (PreH7 : (n <> 0)) (PreH8 : (zd <> 0)),
  (store_Z n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv_2 ))
  ||
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_2 zn ) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv_2 ))
.

Definition mpz_tdiv_r_entail_wit_4_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : (mpz_div_qr_ret_ok retval rv )) (PreH6 : (r = n)) (PreH7 : (n <> 0)) (PreH8 : (zn <> 0)) (PreH9 : (zd <> 0)),
  (store_Z_read0 n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zn <> 0) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv_2 rv_2 ) ”
  &&  (store_Z_read0 n rv_2 )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv_2 )
.

Definition mpz_tdiv_r_return_wit_1_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((qv * zd ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (zd)))) (PreH5 : (rv = 0)),
  (store_Z n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd ))
  ||
  (EX (qv_3: Z)  (rv_3: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_3 * zd ) + rv_3 )) ”
  &&  “ ((Zabs (rv_3)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_3 zn ) ”
  &&  (store_Z n rv_3 )
  **  (store_Z d zd ))
.

Definition mpz_tdiv_r_return_wit_2_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((qv * zd ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (zd)))) (PreH5 : (same_sign rv zn )),
  (store_Z n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd ))
  ||
  (EX (qv_3: Z)  (rv_3: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_3 * zd ) + rv_3 )) ”
  &&  “ ((Zabs (rv_3)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_3 zn ) ”
  &&  (store_Z n rv_3 )
  **  (store_Z d zd ))
.

Definition mpz_tdiv_r_return_wit_3_r_eq_n_read0 :=
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zn <> 0)) (PreH3 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z_read0 n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv_2 rv_2 ) ”
  &&  (store_Z_read0 n rv_2 )
  **  (store_Z d zd )
) \/
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zn <> 0)) (PreH3 : (mpz_div_qr_math 2 zn zd qv rv )),
  (optional_store_Z 0 qv )
|--
  TT && emp 
).

Definition mpz_tdiv_r_return_wit_3_r_eq_n_read0_split_goal_spatial :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zn <> 0)) (PreH3 : (mpz_div_qr_math 2 zn zd qv rv )),
  (optional_store_Z 0 qv )
|--
  TT && emp 
.

Definition mpz_tdiv_r_partial_solve_wit_1_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 = 0) ”
  &&  “ (r = r) ”
  &&  “ (n = n) ”
  &&  “ (d = d) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 = 0) ”
  &&  “ (r = r) ”
  &&  “ (n = n) ”
  &&  “ (d = d) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_tdiv_r_safety_wit_1_r_eq_n : mpz_tdiv_r_safety_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_safety_wit_2_r_eq_n : mpz_tdiv_r_safety_wit_2_r_eq_n.
Axiom proof_of_mpz_tdiv_r_safety_wit_3_r_eq_n_read0 : mpz_tdiv_r_safety_wit_3_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_safety_wit_4_r_eq_n_read0 : mpz_tdiv_r_safety_wit_4_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_entail_wit_1_r_eq_n : mpz_tdiv_r_entail_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_entail_wit_2_r_eq_n_read0 : mpz_tdiv_r_entail_wit_2_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_entail_wit_3_r_eq_n : mpz_tdiv_r_entail_wit_3_r_eq_n.
Axiom proof_of_mpz_tdiv_r_entail_wit_4_r_eq_n_read0 : mpz_tdiv_r_entail_wit_4_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_return_wit_1_r_eq_n : mpz_tdiv_r_return_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_return_wit_2_r_eq_n : mpz_tdiv_r_return_wit_2_r_eq_n.
Axiom proof_of_mpz_tdiv_r_return_wit_3_r_eq_n_read0 : mpz_tdiv_r_return_wit_3_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_partial_solve_wit_1_r_eq_n : mpz_tdiv_r_partial_solve_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0 : mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0.

End VC_Correct.
