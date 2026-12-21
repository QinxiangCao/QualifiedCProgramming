From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_sub_1_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_sub_1_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_1_c_program.ProgramArch.pointer_model}.
Definition basic : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val' n )))
  F.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.
End WithCEnv.
End mpn_sub_1.
End Specs.

Module FnPtrSpec.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_1_c_program.ProgramArch.pointer_model}.
Definition basic : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.basic.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.rp_eq_ap.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.non_alias.
End WithCEnv.
End mpn_sub_1.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_1_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_1_c_program.ProgramArch.pointer_model}.
Definition mpn_sub_1_sig : FuncSig := ([ * u32;  * u32; i32; u32], u32)%ctype.

Definition mpn_sub_1_basic : naive_C_Rules.Spec mpn_sub_1_sig :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.

Definition mpn_sub_1_rp_eq_ap : naive_C_Rules.Spec mpn_sub_1_sig :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val' n )))
  F.

Definition mpn_sub_1_non_alias : naive_C_Rules.Spec mpn_sub_1_sig :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.

End NamedFunctionSpecs.
