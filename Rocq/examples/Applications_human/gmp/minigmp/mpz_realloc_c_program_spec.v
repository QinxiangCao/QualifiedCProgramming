From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_realloc_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_realloc_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition raw : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (sz: Z),
ALL (cap: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as r), (_ as size)) =>
  (“ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  (UIntArray.undef_full ptr cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as r), (_ as size)) retval =>
  (EX (r__mp_alloc: Z) ,
  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (UIntArray.undef_full retval (Z.max (size) (1)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
Definition preserving : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (old: Z),
ALL (cap: Z),
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as r), (_ as size)) =>
  (“ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as r), (_ as size)) retval =>
  (EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (size) (1)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
End WithCEnv.
End mpz_realloc.
Module gmp_realloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32; i32],  * u32)%ctype :=
  fun F =>
ALL (len: Z),
ALL (n: Z),
HoareFun ([ * u32; i32; i32],  * u32)%ctype
  (fun '((_ as old), ((_ as old_size), (_ as size))) =>
  (“ (old_size >= 0) ”
  &&  “ (size >= old_size) ”
  &&  (mpd_store_Z_compact UINT_MOD old n len )
  **  (UIntArray.undef_seg old len old_size )))
  (fun '((_ as old), ((_ as old_size), (_ as size))) retval =>
  ((mpd_store_Z_compact UINT_MOD retval n len )
  **  (UIntArray.undef_seg retval len size )))
  F.
End WithCEnv.
End gmp_realloc_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * u32)%ctype :=
  fun F =>
HoareFun ([i32],  * u32)%ctype
  (fun size =>
  (“ (size >= 0) ”
  &&  emp))
  (fun size retval =>
  ((UIntArray.undef_full retval size )))
  F.
End WithCEnv.
End gmp_alloc_limbs.
Module gmp_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (Z.max (a) (b))) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_max.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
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
Module mpz_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition raw : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.raw.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.preserving.
End WithCEnv.
End mpz_realloc.
Module gmp_realloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_realloc_limbs" ) ) Specs.gmp_realloc_limbs.default.
End WithCEnv.
End gmp_realloc_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
Module gmp_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_max" ) ) Specs.gmp_max.default.
End WithCEnv.
End gmp_max.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_realloc_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
