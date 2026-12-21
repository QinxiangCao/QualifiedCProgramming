From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export create_inverse_coefficients_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_lib.
Module Export ProgramPredicates := create_inverse_coefficients_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mpz_sub.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mpz_set.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mpz_sgn.
Module mod_inv_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mod_inv_gmp.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End WithCEnv.
End mpz_init.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_mpz_struct.
Module create_inverse_coefficients_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End create_inverse_coefficients_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_sub" ) ) Specs.mpz_sub.r_eq_a.
End WithCEnv.
End mpz_sub.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End WithCEnv.
End mpz_set.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End WithCEnv.
End mpz_sgn.
Module mod_inv_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_inv_gmp" ) ) Specs.mod_inv_gmp.low_level_spec.
End WithCEnv.
End mod_inv_gmp.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.default.
End WithCEnv.
End mpz_init.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End WithCEnv.
End malloc_mpz_struct.
Module create_inverse_coefficients_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_inverse_coefficients_gmp" ) ) Specs.create_inverse_coefficients_gmp.default.
End WithCEnv.
End create_inverse_coefficients_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_inverse_coefficients_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
