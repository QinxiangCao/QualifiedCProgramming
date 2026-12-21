From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_cmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_cmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (za: Z),
ALL (zb: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  ((store_Z a za )
  **  (store_Z b zb )))
  (fun '((_ as a), (_ as b)) retval =>
(orp
  (“ (za < zb) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z a za )
  **  (store_Z b zb ))
(orp
  (“ (za = zb) ”
  &&  “ (retval = 0) ”
  &&  (store_Z a za )
  **  (store_Z b zb ))
  (“ (za > zb) ”
  &&  “ (retval = 1) ”
  &&  (store_Z a za )
  **  (store_Z b zb )))))
  F.
End WithCEnv.
End mpz_cmp.
Module mpn_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], i32)%ctype :=
  fun F =>
ALL (val1: Z),
ALL (val2: Z),
HoareFun ([ * u32;  * u32; i32], i32)%ctype
  (fun '((_ as ap), ((_ as bp), (_ as n))) =>
  (“ (0 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )))
  (fun '((_ as ap), ((_ as bp), (_ as n))) retval =>
(orp
  (“ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n ))
(orp
  (“ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n ))
  (“ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )))))
  F.
End WithCEnv.
End mpn_cmp.
End Specs.

Module FnPtrSpec.
Module mpz_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_cmp" ) ) Specs.mpz_cmp.neq.
End WithCEnv.
End mpz_cmp.
Module mpn_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_cmp" ) ) Specs.mpn_cmp.default.
End WithCEnv.
End mpn_cmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_cmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
