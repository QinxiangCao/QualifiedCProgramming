From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_div_qr_invert_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_div_qr_invert_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_div_qr_invert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "gmp_div_inverse";  * u32; i32], void)%ctype :=
  fun F =>
ALL (d: Z),
HoareFun ([ * struct "gmp_div_inverse";  * u32; i32], void)%ctype
  (fun '((_ as inv), ((_ as dp), (_ as dn))) =>
  (“ (dn > 0) ”
  &&  “ (dn <= INT_MAX) ”
  &&  (mpd_store_Z_compact UINT_MOD dp d dn )
  **  (div_inverse_slot inv )))
  (fun '((_ as inv), ((_ as dp), (_ as dn))) (_ : unit) =>
  ((mpd_store_Z_compact UINT_MOD dp d dn )
  **  (store_div_inverse inv dn d )))
  F.
End WithCEnv.
End mpn_div_qr_invert.
Module mpn_div_qr_2_invert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "gmp_div_inverse"; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * struct "gmp_div_inverse"; u32; u32], void)%ctype
  (fun '((_ as inv), ((_ as d1), (_ as d0))) =>
  (“ (0 < d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  (div_inverse_slot inv )))
  (fun '((_ as inv), ((_ as d1), (_ as d0))) (_ : unit) =>
  ((store_div_inverse inv 2 ((d1 * UINT_MOD ) + d0 ) )))
  F.
End WithCEnv.
End mpn_div_qr_2_invert.
Module mpn_div_qr_1_invert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "gmp_div_inverse"; u32], void)%ctype :=
  fun F =>
HoareFun ([ * struct "gmp_div_inverse"; u32], void)%ctype
  (fun '((_ as inv), (_ as d)) =>
  (“ (0 < d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  (div_inverse_slot inv )))
  (fun '((_ as inv), (_ as d)) (_ : unit) =>
  ((store_div_inverse inv 1 d )))
  F.
End WithCEnv.
End mpn_div_qr_1_invert.
Module mpn_invert_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32; u32], u32)%ctype :=
  fun F =>
HoareFun ([u32; u32], u32)%ctype
  (fun '((_ as u1), (_ as u0)) =>
  (“ ((UINT_MOD ÷ 2 ) <= u1) ”
  &&  “ (u1 <= UINT_MAX) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 <= UINT_MAX) ”
  &&  emp))
  (fun '((_ as u1), (_ as u0)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (((retval + UINT_MOD ) * ((UINT_MOD * u1 ) + u0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * u1 ) + u0 ) )) ”
  &&  emp))
  F.
End WithCEnv.
End mpn_invert_3by2.
Module gmp_clz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32], u32)%ctype :=
  fun F =>
HoareFun ([u32], u32)%ctype
  (fun x =>
  (“ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (x * (Z.pow (2) (retval)) )) ”
  &&  “ ((x * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_clz.
End Specs.

Module FnPtrSpec.
Module mpn_div_qr_invert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_invert" ) ) Specs.mpn_div_qr_invert.default.
End WithCEnv.
End mpn_div_qr_invert.
Module mpn_div_qr_2_invert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_2_invert" ) ) Specs.mpn_div_qr_2_invert.default.
End WithCEnv.
End mpn_div_qr_2_invert.
Module mpn_div_qr_1_invert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_1_invert" ) ) Specs.mpn_div_qr_1_invert.default.
End WithCEnv.
End mpn_div_qr_1_invert.
Module mpn_invert_3by2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_invert_3by2" ) ) Specs.mpn_invert_3by2.default.
End WithCEnv.
End mpn_invert_3by2.
Module gmp_clz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_clz" ) ) Specs.gmp_clz.default.
End WithCEnv.
End gmp_clz.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_div_qr_invert_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
