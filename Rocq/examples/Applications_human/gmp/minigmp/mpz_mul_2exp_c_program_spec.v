From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_mul_2exp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_mul_2exp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_mul_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype
  (fun '((_ as r), ((_ as u), (_ as bits))) =>
  (“ (r = u) ”
  &&  “ (bits >= 0) ”
  &&  “ (mpz_mul_2exp_fits z bits ) ”
  &&  (store_Z r z )))
  (fun '((_ as r), ((_ as u), (_ as bits))) (_ : unit) =>
  (“ (r = u) ”
  &&  (store_Z r (z * (Z.pow (2) (bits)) ) )))
  F.
End WithCEnv.
End mpz_mul_2exp.
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l_up: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) =>
  (“ (n > 0) ”
  &&  “ (off >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (rp = (up + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full up n l_up )
  **  (UIntArray.undef_seg up n (n + off ) )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) retval =>
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l_up)) * (Z.pow (2) (cnt)) )) ”
  &&  (UIntArray.undef_seg up 0 off )
  **  (UIntArray.seg rp 0 n l_out )))
  F.
End WithCEnv.
End mpn_lshift.
Module mpn_zero.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * u32; i32], void)%ctype
  (fun '((_ as rp), (_ as n)) =>
  (“ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  (UIntArray.undef_seg rp 0 n )))
  (fun '((_ as rp), (_ as n)) (_ : unit) =>
  (EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = 0) ”
  &&  (UIntArray.full rp n l )))
  F.
End WithCEnv.
End mpn_zero.
Module mpn_copyd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  (“ (n >= 0) ”
  &&  “ (off >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (d = (s + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full s n l )
  **  (UIntArray.undef_seg s n (n + off ) )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  (“ (d = (s + (off * sizeof(UINT)))) ”
  &&  (UIntArray.undef_seg s 0 off )
  **  (UIntArray.seg d 0 n ((@sublist Z) (0) (n) (l)) )))
  F.
End WithCEnv.
End mpn_copyd.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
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
Module mpz_mul_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_mul_2exp" ) ) Specs.mpz_mul_2exp.eq.
End WithCEnv.
End mpz_mul_2exp.
Module mpn_lshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_lshift" ) ) Specs.mpn_lshift.shifted.
End WithCEnv.
End mpn_lshift.
Module mpn_zero.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_zero" ) ) Specs.mpn_zero.default.
End WithCEnv.
End mpn_zero.
Module mpn_copyd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_copyd" ) ) Specs.mpn_copyd.shifted.
End WithCEnv.
End mpn_copyd.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.preserving.
End WithCEnv.
End mrz_realloc_if.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_mul_2exp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
