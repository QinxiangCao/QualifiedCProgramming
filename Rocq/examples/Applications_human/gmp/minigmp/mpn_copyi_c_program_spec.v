From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_copyi_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_copyi_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_copyi_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_copyi_c_program.ProgramArch.pointer_model}.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )))
  F.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  (“ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full d (n + off ) l )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  ((UIntArray.seg d 0 n ((@sublist Z) (off) ((off + n )) (l)) )
  **  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )))
  F.
End WithCEnv.
End mpn_copyi.
End Specs.

Module FnPtrSpec.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_copyi_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_copyi_c_program.ProgramArch.pointer_model}.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.non_alias.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.shifted.
End WithCEnv.
End mpn_copyi.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_copyi_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_copyi_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
