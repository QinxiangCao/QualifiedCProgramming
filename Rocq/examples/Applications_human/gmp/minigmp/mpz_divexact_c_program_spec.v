From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_divexact_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_divexact_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_divexact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as q), ((_ as num), (_ as den))) =>
  (“ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )))
  (fun '((_ as q), ((_ as num), (_ as den))) (_ : unit) =>
  ((store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )))
  F.
End WithCEnv.
End mpz_divexact.
Module mpz_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Definition nonalias : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (old_r: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )
  **  (optional_store_Z r0 old_r )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )
  **  (optional_store_Z r0 rv )))
  F.
End WithCEnv.
End mpz_div_qr.
End Specs.

Module FnPtrSpec.
Module mpz_divexact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_divexact" ) ) Specs.mpz_divexact.default.
End WithCEnv.
End mpz_divexact.
Module mpz_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.nonalias.
End WithCEnv.
End mpz_div_qr.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_divexact_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
