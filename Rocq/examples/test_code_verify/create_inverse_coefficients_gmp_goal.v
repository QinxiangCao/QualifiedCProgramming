From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import create_inverse_coefficients_gmp_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.test_code_verify Require Import create_inverse_coefficients_gmp_c_program_spec.
Import create_inverse_coefficients_gmp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_lib.
Local Open Scope sac_scope.

(*----- Function create_inverse_coefficients_gmp -----*)

Definition create_inverse_coefficients_gmp_safety_wit_1 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (zf < 0)) (PreH2 : (retval_3 = (-1))) (PreH3 : (mod_inverse_spec zp zs inv )) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (scale <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (p <> 0)) (PreH9 : (inverse_scale <> 0)) (PreH10 : (inverse_factor <> 0)) (PreH11 : (inverse_scale <> inverse_factor)) (PreH12 : (prime zp )) (PreH13 : (0 < zs)) (PreH14 : (zs < zp)) (PreH15 : (0 <= zf)) (PreH16 : (zf < zp)),
  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor_result" ) )) # Ptr  |-> retval_2)
  **  ((( &( "scale_result" ) )) # Ptr  |-> retval)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor)
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ False ”
.

Definition create_inverse_coefficients_gmp_safety_wit_2 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (zf = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : (mod_inverse_spec zp zs inv )) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (scale <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (p <> 0)) (PreH9 : (inverse_scale <> 0)) (PreH10 : (inverse_factor <> 0)) (PreH11 : (inverse_scale <> inverse_factor)) (PreH12 : (prime zp )) (PreH13 : (0 < zs)) (PreH14 : (zs < zp)) (PreH15 : (0 <= zf)) (PreH16 : (zf < zp)),
  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor_result" ) )) # Ptr  |-> retval_2)
  **  ((( &( "scale_result" ) )) # Ptr  |-> retval)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor)
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition create_inverse_coefficients_gmp_safety_wit_3 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (zf > 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (mod_inverse_spec zp zs inv )) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (scale <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (p <> 0)) (PreH9 : (inverse_scale <> 0)) (PreH10 : (inverse_factor <> 0)) (PreH11 : (inverse_scale <> inverse_factor)) (PreH12 : (prime zp )) (PreH13 : (0 < zs)) (PreH14 : (zs < zp)) (PreH15 : (0 <= zf)) (PreH16 : (zf < zp)),
  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor_result" ) )) # Ptr  |-> retval_2)
  **  ((( &( "scale_result" ) )) # Ptr  |-> retval)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor)
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition create_inverse_coefficients_gmp_safety_wit_4 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf = 0)) (PreH3 : (retval_3 = 0)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor_result" ) )) # Ptr  |-> retval_2)
  **  ((( &( "scale_result" ) )) # Ptr  |-> retval)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor)
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ False ”
.

Definition create_inverse_coefficients_gmp_safety_wit_5 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor_result" ) )) # Ptr  |-> retval_2)
  **  ((( &( "scale_result" ) )) # Ptr  |-> retval)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor)
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ False ”
.

Definition create_inverse_coefficients_gmp_return_wit_1 :=
(
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (store_Z retval_2 (zp - zf ) )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  ((inverse_scale) # Ptr  |-> retval)
  **  ((inverse_factor) # Ptr  |-> retval_2)
|--
  EX (si: Z)  (fi: Z)  (zi: Z)  (zback: Z) ,
  “ (si <> 0) ”
  &&  “ (fi <> 0) ”
  &&  “ (mod_inverse_spec zp zs zi ) ”
  &&  “ (0 <= zi) ”
  &&  “ (zi < zp) ”
  &&  “ (0 <= zback) ”
  &&  “ (zback < zp) ”
  &&  “ (((zf + zback ) % ( zp ) ) = 0) ”
  &&  “ ((zf = 0) -> (zback = 0)) ”
  &&  “ ((zf <> 0) -> (zback = (zp - zf ))) ”
  &&  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |-> si)
  **  ((inverse_factor) # Ptr  |-> fi)
  **  (store_Z si zi )
  **  (store_Z fi zback )
) \/
(
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  TT && emp 
|--
  “ (((zf + (zp - zf ) ) % ( zp ) ) = 0) ”
  &&  “ (inv < zp) ”
  &&  “ (0 <= inv) ”
  &&  emp
).

Definition create_inverse_coefficients_gmp_return_wit_1_split_goal_1 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (((zf + (zp - zf ) ) % ( zp ) ) = 0)
.

Definition create_inverse_coefficients_gmp_return_wit_1_split_goal_2 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (inv < zp)
.

Definition create_inverse_coefficients_gmp_return_wit_1_split_goal_3 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (0 <= inv)
.

Definition create_inverse_coefficients_gmp_return_wit_2 :=
(
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (zf = 0)) (PreH3 : (retval_3 = 0)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((inverse_scale) # Ptr  |-> retval)
  **  ((inverse_factor) # Ptr  |-> retval_2)
|--
  EX (si: Z)  (fi: Z)  (zi: Z)  (zback: Z) ,
  “ (si <> 0) ”
  &&  “ (fi <> 0) ”
  &&  “ (mod_inverse_spec zp zs zi ) ”
  &&  “ (0 <= zi) ”
  &&  “ (zi < zp) ”
  &&  “ (0 <= zback) ”
  &&  “ (zback < zp) ”
  &&  “ (((zf + zback ) % ( zp ) ) = 0) ”
  &&  “ ((zf = 0) -> (zback = 0)) ”
  &&  “ ((zf <> 0) -> (zback = (zp - zf ))) ”
  &&  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |-> si)
  **  ((inverse_factor) # Ptr  |-> fi)
  **  (store_Z si zi )
  **  (store_Z fi zback )
) \/
(
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (zf = 0)) (PreH3 : (retval_3 = 0)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  TT && emp 
|--
  “ (((0 + 0 ) % ( zp ) ) = 0) ”
  &&  “ (inv < zp) ”
  &&  “ (0 <= inv) ”
  &&  emp
).

Definition create_inverse_coefficients_gmp_return_wit_2_split_goal_1 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (zf = 0)) (PreH3 : (retval_3 = 0)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (((0 + 0 ) % ( zp ) ) = 0)
.

Definition create_inverse_coefficients_gmp_return_wit_2_split_goal_2 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (zf = 0)) (PreH3 : (retval_3 = 0)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (inv < zp)
.

Definition create_inverse_coefficients_gmp_return_wit_2_split_goal_3 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (zf = 0)) (PreH3 : (retval_3 = 0)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (0 <= inv)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_1 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z)  (PreH1 : (scale <> 0)) (PreH2 : (factor <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inverse_scale <> 0)) (PreH5 : (inverse_factor <> 0)) (PreH6 : (inverse_scale <> inverse_factor)) (PreH7 : (prime zp )) (PreH8 : (0 < zs)) (PreH9 : (zs < zp)) (PreH10 : (0 <= zf)) (PreH11 : (zf < zp)),
  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_2 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (scale <> 0)) (PreH3 : (factor <> 0)) (PreH4 : (p <> 0)) (PreH5 : (inverse_scale <> 0)) (PreH6 : (inverse_factor <> 0)) (PreH7 : (inverse_scale <> inverse_factor)) (PreH8 : (prime zp )) (PreH9 : (0 < zs)) (PreH10 : (zs < zp)) (PreH11 : (0 <= zf)) (PreH12 : (zf < zp)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_3 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (p <> 0)) (PreH6 : (inverse_scale <> 0)) (PreH7 : (inverse_factor <> 0)) (PreH8 : (inverse_scale <> inverse_factor)) (PreH9 : (prime zp )) (PreH10 : (0 < zs)) (PreH11 : (zs < zp)) (PreH12 : (0 <= zf)) (PreH13 : (zf < zp)),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_4 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (p <> 0)) (PreH6 : (inverse_scale <> 0)) (PreH7 : (inverse_factor <> 0)) (PreH8 : (inverse_scale <> inverse_factor)) (PreH9 : (prime zp )) (PreH10 : (0 < zs)) (PreH11 : (zs < zp)) (PreH12 : (0 <= zf)) (PreH13 : (zf < zp)),
  (store_Z retval 0 )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_5 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (p <> 0)) (PreH6 : (inverse_scale <> 0)) (PreH7 : (inverse_factor <> 0)) (PreH8 : (inverse_scale <> inverse_factor)) (PreH9 : (prime zp )) (PreH10 : (0 < zs)) (PreH11 : (zs < zp)) (PreH12 : (0 <= zf)) (PreH13 : (zf < zp)),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  (store_Z retval 0 )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  (store_Z factor zf )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_6 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z)  (PreH1 : (mod_inverse_spec zp zs inv )) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (scale <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (p <> 0)) (PreH7 : (inverse_scale <> 0)) (PreH8 : (inverse_factor <> 0)) (PreH9 : (inverse_scale <> inverse_factor)) (PreH10 : (prime zp )) (PreH11 : (0 < zs)) (PreH12 : (zs < zp)) (PreH13 : (0 <= zf)) (PreH14 : (zf < zp)),
  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  (store_Z factor zf )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (mod_inverse_spec zp zs inv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_7 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  (store_Z p zp )
  **  (store_Z retval_2 0 )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (retval_3 <> 0) ”
  &&  “ (zf > 0) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (mod_inverse_spec zp zs inv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z p zp )
  **  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_8 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z) (inv: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (zf > 0)) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (scale <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (p <> 0)) (PreH10 : (inverse_scale <> 0)) (PreH11 : (inverse_factor <> 0)) (PreH12 : (inverse_scale <> inverse_factor)) (PreH13 : (prime zp )) (PreH14 : (0 < zs)) (PreH15 : (zs < zp)) (PreH16 : (0 <= zf)) (PreH17 : (zf < zp)),
  (store_Z retval_2 zp )
  **  (store_Z p zp )
  **  (store_Z factor zf )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
|--
  “ (retval_2 = retval_2) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (zf > 0) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (mod_inverse_spec zp zs inv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < zs) ”
  &&  “ (zs < zp) ”
  &&  “ (0 <= zf) ”
  &&  “ (zf < zp) ”
  &&  (store_Z retval_2 zp )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  (store_Z retval inv )
  **  (store_Z scale zs )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_create_inverse_coefficients_gmp_safety_wit_1 : create_inverse_coefficients_gmp_safety_wit_1.
Axiom proof_of_create_inverse_coefficients_gmp_safety_wit_2 : create_inverse_coefficients_gmp_safety_wit_2.
Axiom proof_of_create_inverse_coefficients_gmp_safety_wit_3 : create_inverse_coefficients_gmp_safety_wit_3.
Axiom proof_of_create_inverse_coefficients_gmp_safety_wit_4 : create_inverse_coefficients_gmp_safety_wit_4.
Axiom proof_of_create_inverse_coefficients_gmp_safety_wit_5 : create_inverse_coefficients_gmp_safety_wit_5.
Axiom proof_of_create_inverse_coefficients_gmp_return_wit_1 : create_inverse_coefficients_gmp_return_wit_1.
Axiom proof_of_create_inverse_coefficients_gmp_return_wit_2 : create_inverse_coefficients_gmp_return_wit_2.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_1 : create_inverse_coefficients_gmp_partial_solve_wit_1.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_2 : create_inverse_coefficients_gmp_partial_solve_wit_2.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_3 : create_inverse_coefficients_gmp_partial_solve_wit_3.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_4 : create_inverse_coefficients_gmp_partial_solve_wit_4.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_5 : create_inverse_coefficients_gmp_partial_solve_wit_5.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_6 : create_inverse_coefficients_gmp_partial_solve_wit_6.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_7 : create_inverse_coefficients_gmp_partial_solve_wit_7.
Axiom proof_of_create_inverse_coefficients_gmp_partial_solve_wit_8 : create_inverse_coefficients_gmp_partial_solve_wit_8.

End VC_Correct.
