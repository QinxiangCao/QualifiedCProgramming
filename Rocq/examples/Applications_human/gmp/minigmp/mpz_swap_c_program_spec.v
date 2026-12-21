From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_swap_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_swap_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Definition u_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z_read0 u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u m )
  **  (store_Z_read0 v n )))
  F.
Definition plain : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u m )
  **  (store_Z v n )))
  F.
End WithCEnv.
End mpz_swap.
Module mp_ptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * u32;  *  * u32], void)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
HoareFun ([ *  * u32;  *  * u32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Ptr  |-> px)
  **  ((y) # Ptr  |-> py)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (((x) # Ptr  |-> py)
  **  ((y) # Ptr  |-> px)))
  F.
End WithCEnv.
End mp_ptr_swap.
Module int_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int  |-> px)
  **  ((y) # Int  |-> py)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (((x) # Int  |-> py)
  **  ((y) # Int  |-> px)))
  F.
End WithCEnv.
End int_swap.
End Specs.

Module FnPtrSpec.
Module mpz_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Definition u_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_swap" ) ) Specs.mpz_swap.u_read0.
Definition plain : Assertion :=
  func_ptr_spec ( &( "mpz_swap" ) ) Specs.mpz_swap.plain.
End WithCEnv.
End mpz_swap.
Module mp_ptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mp_ptr_swap" ) ) Specs.mp_ptr_swap.default.
End WithCEnv.
End mp_ptr_swap.
Module int_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "int_swap" ) ) Specs.int_swap.default.
End WithCEnv.
End int_swap.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_swap_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
