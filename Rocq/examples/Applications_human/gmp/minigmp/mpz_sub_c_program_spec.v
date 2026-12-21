From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_sub_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_sub_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (zb: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za - zb ) )
  **  (store_Z b zb )))
  F.
Definition nonalias : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )))
  F.
End WithCEnv.
End mpz_sub.
Module mpz_abs_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mpz_abs_sub.
Module mpz_abs_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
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
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )))
  F.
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
  ((store_Z_with_old_size a za ((Zabs (za)) + (Zabs (zb)) ) retval )
  **  (store_Z b zb )))
  F.
End WithCEnv.
End mpz_abs_add.
End Specs.

Module FnPtrSpec.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_sub" ) ) Specs.mpz_sub.r_eq_a.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpz_sub" ) ) Specs.mpz_sub.nonalias.
End WithCEnv.
End mpz_sub.
Module mpz_abs_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpz_abs_sub" ) ) Specs.mpz_abs_sub.non_alias.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_abs_sub" ) ) Specs.mpz_abs_sub.r_eq_a.
End WithCEnv.
End mpz_abs_sub.
Module mpz_abs_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpz_abs_add" ) ) Specs.mpz_abs_add.non_alias.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_abs_add" ) ) Specs.mpz_abs_add.r_eq_a.
End WithCEnv.
End mpz_abs_add.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_sub_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
