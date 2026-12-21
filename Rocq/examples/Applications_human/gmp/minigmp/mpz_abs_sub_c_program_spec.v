From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_abs_sub_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_abs_sub_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_abs_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (za: Z),
ALL (zb: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )))
  (fun '((_ as r), ((_ as a), (_ as b))) retval =>
  ((store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) retval )
  **  (store_Z b zb )))
  F.
Definition non_alias : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) retval =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )))
  F.
End WithCEnv.
End mpz_abs_sub.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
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
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mpn_sub.
Module mpn_cmp4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32;  * u32; i32], i32)%ctype :=
  fun F =>
ALL (val1: Z),
ALL (val2: Z),
HoareFun ([ * u32; i32;  * u32; i32], i32)%ctype
  (fun '((_ as ap), ((_ as an), ((_ as bp), (_ as bn)))) =>
  (“ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )))
  (fun '((_ as ap), ((_ as an), ((_ as bp), (_ as bn)))) retval =>
(orp
  (“ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn ))
(orp
  (“ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn ))
  (“ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )))))
  F.
End WithCEnv.
End mpn_cmp4.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition preserving : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (old: Z),
ALL (cap: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as z), (_ as n)) =>
  (“ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign m old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as z), (_ as n)) retval =>
  (EX (z__mp_alloc: Z) ,
  “ (same_sign m old ) ”
  &&  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
End WithCEnv.
End mrz_realloc_if.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_abs.
End Specs.

Module FnPtrSpec.
Module mpz_abs_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_abs_sub" ) ) Specs.mpz_abs_sub.r_eq_a.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpz_abs_sub" ) ) Specs.mpz_abs_sub.non_alias.
End WithCEnv.
End mpz_abs_sub.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition plain : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.plain.
End WithCEnv.
End mpn_normalized_size.
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.non_alias.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.rp_eq_ap.
Definition rp_eq_bp : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.rp_eq_bp.
End WithCEnv.
End mpn_sub.
Module mpn_cmp4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_cmp4" ) ) Specs.mpn_cmp4.default.
End WithCEnv.
End mpn_cmp4.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.preserving.
End WithCEnv.
End mrz_realloc_if.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_abs_sub_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
