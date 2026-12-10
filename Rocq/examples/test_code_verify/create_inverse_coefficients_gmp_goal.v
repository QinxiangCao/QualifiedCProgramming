From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_sub.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (zb: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as result), ((_ as a), (_ as b))) =>
  (“ (result = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )))
  (fun '((_ as result), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za - zb ) )
  **  (store_Z b zb )))
  F.
End mpz_sub.
Module mpz_set.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as result), (_ as value)) =>
  ((store_Z result old )
  **  (store_Z value z )))
  (fun '((_ as result), (_ as value)) (_ : unit) =>
  ((store_Z result z )
  **  (store_Z value z )))
  F.
End mpz_set.
Module mpz_sgn.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct"], i32)%ctype
  (fun x =>
  ((store_Z x z )))
  (fun x retval =>
(orp
  (“ (z < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z x z ))
(orp
  (“ (z = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z x z ))
  (“ (z > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z x z )))))
  F.
End mpz_sgn.
Module mod_inv_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (za: Z),
ALL (zp: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as result), ((_ as value), (_ as p))) =>
  (“ (result <> 0) ”
  &&  “ (value <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z result old )
  **  (store_Z value za )
  **  (store_Z p zp )))
  (fun '((_ as result), ((_ as value), (_ as p))) (_ : unit) =>
  (EX (inv: Z) ,
  “ (mod_inverse_spec zp za inv ) ”
  &&  (store_Z result inv )
  **  (store_Z value za )
  **  (store_Z p zp )))
  F.
End mod_inv_gmp.
Module mpz_init.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End mpz_init.
Module malloc_mpz_struct.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End malloc_mpz_struct.
Module create_inverse_coefficients_gmp.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  *  * struct "__mpz_struct";  *  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (zs: Z),
ALL (zf: Z),
ALL (zp: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  *  * struct "__mpz_struct";  *  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as scale), ((_ as factor), ((_ as p), ((_ as inverse_scale), (_ as inverse_factor))))) =>
  (“ (scale <> 0) ”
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
  **  ((inverse_factor) # Ptr  |->_)))
  (fun '((_ as scale), ((_ as factor), ((_ as p), ((_ as inverse_scale), (_ as inverse_factor))))) (_ : unit) =>
  (EX (si: Z)  (fi: Z)  (zi: Z)  (zback: Z) ,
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
  **  (store_Z fi zback )))
  F.
End create_inverse_coefficients_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_sub.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_sub" ) ) Specs.mpz_sub.r_eq_a.
End mpz_sub.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
Module mpz_sgn.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End mpz_sgn.
Module mod_inv_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_inv_gmp" ) ) Specs.mod_inv_gmp.low_level_spec.
End mod_inv_gmp.
Module mpz_init.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.default.
End mpz_init.
Module malloc_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End malloc_mpz_struct.
Module create_inverse_coefficients_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_inverse_coefficients_gmp" ) ) Specs.create_inverse_coefficients_gmp.default.
End create_inverse_coefficients_gmp.
End FnPtrSpec.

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
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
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
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_3 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (p <> 0)) (PreH6 : (inverse_scale <> 0)) (PreH7 : (inverse_factor <> 0)) (PreH8 : (inverse_scale <> inverse_factor)) (PreH9 : (prime zp )) (PreH10 : (0 < zs)) (PreH11 : (zs < zp)) (PreH12 : (0 <= zf)) (PreH13 : (zf < zp)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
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
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z scale zs )
  **  (store_Z factor zf )
  **  (store_Z p zp )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)
.

Definition create_inverse_coefficients_gmp_partial_solve_wit_4 :=
forall (zs: Z) (zf: Z) (zp: Z) (scale: Z) (factor: Z) (p: Z) (inverse_scale: Z) (inverse_factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (p <> 0)) (PreH6 : (inverse_scale <> 0)) (PreH7 : (inverse_factor <> 0)) (PreH8 : (inverse_scale <> inverse_factor)) (PreH9 : (prime zp )) (PreH10 : (0 < zs)) (PreH11 : (zs < zp)) (PreH12 : (0 <= zf)) (PreH13 : (zf < zp)),
  (store_Z retval 0 )
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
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
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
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
