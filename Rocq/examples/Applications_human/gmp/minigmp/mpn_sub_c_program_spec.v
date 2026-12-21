From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpn_sub_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpn_sub_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Definition rp_eq_bp : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (rp = bp) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_seg rp bn an )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
  F.
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (rp = ap) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD ap val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )))
  F.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
  F.
End WithCEnv.
End mpn_sub.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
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
Module mpn_sub_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r n )))
  F.
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val_r n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  F.
Definition rp_eq_bp : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD rp val_r n )))
  F.
End WithCEnv.
End mpn_sub_n.
End Specs.

Module FnPtrSpec.
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Definition rp_eq_bp : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.rp_eq_bp.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.rp_eq_ap.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.non_alias.
End WithCEnv.
End mpn_sub.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.rp_eq_ap.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.non_alias.
End WithCEnv.
End mpn_sub_1.
Module mpn_sub_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.non_alias.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.rp_eq_ap.
Definition rp_eq_bp : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.rp_eq_bp.
End WithCEnv.
End mpn_sub_n.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpn_sub_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
