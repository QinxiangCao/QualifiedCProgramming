From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.Verification Require Import SpecImplementation.
From SimpleC.EE.Applications_human.minigmp Require Export mpz_neg_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Module Export ProgramPredicates := mpz_neg_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition exported : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u (-m) )
  **  (store_Z v m )))
  F.
Definition requires_exported_from_default
  {I : SpecImplementation CEnv "mpz_neg"%string "default"%string (naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype)} : Prop :=
  forall F, implementation_spec I F |-- exported F.
End WithCEnv.
End mpz_neg.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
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
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (len: Z),
HoareFun ([ * u32; i32], void)%ctype
  (fun '((_ as old), (_ as size)) =>
  ((mpd_store_Z_compact UINT_MOD old n len )
  **  (UIntArray.undef_seg old len size )))
  (fun '((_ as old), (_ as size)) (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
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
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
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
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition exported : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.exported.
End WithCEnv.
End mpz_neg.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.default.
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_free_limbs" ) ) Specs.gmp_free_limbs.default.
End WithCEnv.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_h_program.ProgramArch.pointer_model}.
Definition mpz_neg_sig : FuncSig := ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype.

Definition mpz_neg_exported : naive_C_Rules.Spec mpz_neg_sig :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u (-m) )
  **  (store_Z v m )))
  F.

End NamedFunctionSpecs.
