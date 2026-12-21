From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_normalized_size_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_normalized_size_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_normalized_size_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_normalized_size_c_program.ProgramArch.pointer_model}.
Definition read0 : naive_C_Rules.Spec ([ * u32; i32], i32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32; i32], i32)%ctype
  (fun '((_ as xp), (_ as n)) =>
  (“ (n > 0) ”
  &&  (mpd_store_Z UINT_MOD xp val n )))
  (fun '((_ as xp), (_ as n)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  (mpd_store_Z_compact_read0 xp val retval )
  **  (UIntArray.undef_seg xp (Zmax (retval) (1)) n )))
  F.
Definition plain : naive_C_Rules.Spec ([ * u32; i32], i32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32; i32], i32)%ctype
  (fun '((_ as xp), (_ as n)) =>
  (“ (0 <= n) ”
  &&  (mpd_store_Z UINT_MOD xp val n )))
  (fun '((_ as xp), (_ as n)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD xp val retval )
  **  (UIntArray.undef_seg xp retval n )))
  F.
End WithCEnv.
End mpn_normalized_size.
End Specs.

Module FnPtrSpec.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_normalized_size_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_normalized_size_c_program.ProgramArch.pointer_model}.
Definition read0 : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.read0.
Definition plain : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.plain.
End WithCEnv.
End mpn_normalized_size.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_normalized_size_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_normalized_size_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
