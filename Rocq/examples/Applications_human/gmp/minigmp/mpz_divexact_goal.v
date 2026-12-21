From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_divexact_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_divexact_c_program_spec.
Import mpz_divexact_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_divexact -----*)

Definition mpz_divexact_safety_wit_1 :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "num" ) )) # Ptr  |-> num)
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_divexact_safety_wit_2 :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "num" ) )) # Ptr  |-> num)
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpz_divexact_entail_wit_1 :=
(
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
|--
  “ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
) \/
(
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
|--
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 0 )
).

Definition mpz_divexact_entail_wit_1_split_goal_spatial :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
|--
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_divexact_entail_wit_2 :=
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  EX (qv_2: Z)  (rv_2: Z) ,
  “ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  “ (qv_2 = (zn ÷ zd )) ”
  &&  “ (rv_2 = 0) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv_2 rv_2 ) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv_2 )
  **  (optional_store_Z 0 rv_2 )
) \/
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q qv )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 rv )
|--
  “ (mpz_div_qr_math 2 zn zd (zn ÷ zd ) 0 ) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q (zn ÷ zd ) )
  **  (optional_store_Z 0 0 )
).

Definition mpz_divexact_entail_wit_2_split_goal_1 :=
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q qv )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 rv )
|--
  “ (mpz_div_qr_math 2 zn zd (zn ÷ zd ) 0 ) ”
.

Definition mpz_divexact_entail_wit_2_split_goal_spatial :=
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q qv )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 rv )
|--
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q (zn ÷ zd ) )
  **  (optional_store_Z 0 0 )
.

Definition mpz_divexact_return_wit_1 :=
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (qv: Z) (rv: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))) (PreH4 : (qv = (zn ÷ zd ))) (PreH5 : (rv = 0)) (PreH6 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  (store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )
) \/
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (qv: Z) (rv: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))) (PreH4 : (qv = (zn ÷ zd ))) (PreH5 : (rv = 0)) (PreH6 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  (store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )
).

Definition mpz_divexact_return_wit_1_split_goal_spatial :=
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (qv: Z) (rv: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))) (PreH4 : (qv = (zn ÷ zd ))) (PreH5 : (rv = 0)) (PreH6 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  (store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )
.

Definition mpz_divexact_partial_solve_wit_1 :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
|--
  “ (q = q) ”
  &&  “ (0 = 0) ”
  &&  “ (num = num) ”
  &&  “ (den = den) ”
  &&  “ (2 = 2) ”
  &&  “ (zd <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_divexact_safety_wit_1 : mpz_divexact_safety_wit_1.
Axiom proof_of_mpz_divexact_safety_wit_2 : mpz_divexact_safety_wit_2.
Axiom proof_of_mpz_divexact_entail_wit_1 : mpz_divexact_entail_wit_1.
Axiom proof_of_mpz_divexact_entail_wit_2 : mpz_divexact_entail_wit_2.
Axiom proof_of_mpz_divexact_return_wit_1 : mpz_divexact_return_wit_1.
Axiom proof_of_mpz_divexact_partial_solve_wit_1 : mpz_divexact_partial_solve_wit_1.

End VC_Correct.
