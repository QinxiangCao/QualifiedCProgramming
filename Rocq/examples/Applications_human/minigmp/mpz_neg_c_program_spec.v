From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.Verification Require Import SpecImplementation.
From SimpleC.EE.Applications_human.minigmp Require Export mpz_neg_c_program.
Require Import SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Require Import SimpleC.EE.Applications_human.minigmp.mpz_neg_lib.
Module Export ProgramPredicates := mpz_neg_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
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
Definition exported : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.Specs.mpz_neg.exported.
#[global] Instance instance_default :
  SpecImplementation CEnv "mpz_neg"%string "default"%string (naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype) :=
  {| implementation_spec := default |}.
End WithCEnv.
End mpz_neg.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.Specs.mpn_copyi.default.
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.Specs.gmp_free_limbs.default.
End WithCEnv.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * u32)%ctype := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.Specs.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End Specs.

Module FnPtrSpec.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.default.
Definition exported : Assertion := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.FnPtrSpec.mpz_neg.exported.
End WithCEnv.
End mpz_neg.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.FnPtrSpec.mpn_copyi.default.
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.FnPtrSpec.gmp_free_limbs.default.
End WithCEnv.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.FnPtrSpec.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.FnPtrSpec.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_neg_c_program.ProgramArch.pointer_model}.
Definition mpz_neg_sig : FuncSig := ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype.

Definition mpz_neg_default : naive_C_Rules.Spec mpz_neg_sig :=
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
