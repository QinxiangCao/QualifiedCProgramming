From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export memmove_bytes_h_program.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Module Export ProgramPredicates := memmove_bytes_h_program.RecordPredicates(Snaive_C_Rules64).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mm_store_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8; u8], void)%ctype :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8; u8], void)%ctype
  (fun '((_ as p), (_ as value)) =>
  (“ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in p b1 n1 b2 n2 ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  (fun '((_ as p), (_ as value)) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_write (m) (p) (((@Some Z) (value)))))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_write (m) (p) (((@Some Z) (value)))))) )))
  F.
End WithCEnv.
End mm_store_byte.
Module mm_load_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8], u8)%ctype :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8], u8)%ctype
  (fun p =>
  (“ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (mm_in p b1 n1 b2 n2 ) ”
  &&  “ (mm_initialized m p ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  (fun p retval =>
  (“ ((mm_lookup (m) (p)) = ((@Some Z) (retval))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 255) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  F.
End WithCEnv.
End mm_load_byte.
End Specs.

Module FnPtrSpec.
Module mm_store_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mm_store_byte" ) ) Specs.mm_store_byte.default.
End WithCEnv.
End mm_store_byte.
Module mm_load_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mm_load_byte" ) ) Specs.mm_load_byte.default.
End WithCEnv.
End mm_load_byte.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
