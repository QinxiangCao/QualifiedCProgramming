From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export memmove_loops_c_program.
Require Import SimpleC.EE.stdlib.glibc.memmove_bytes_h_program_spec.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Require Import SimpleC.EE.stdlib.glibc.memmove_contract_lib.
Module Export ProgramPredicates := memmove_loops_c_program.RecordPredicates(Snaive_C_Rules64).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mm_copy_backward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8;  * u8; u64], void)%ctype :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (src <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.
End WithCEnv.
End mm_copy_backward.
Module mm_copy_forward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8;  * u8; u64], void)%ctype :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.
Definition direction_spec : Snaive_C_Rules64.Spec ([ * u8;  * u8; u64], void)%ctype :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (mm_forward_ok src dest n ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.
End WithCEnv.
End mm_copy_forward.
Module mm_store_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8; u8], void)%ctype := SimpleC.EE.stdlib.glibc.memmove_bytes_h_program_spec.Specs.mm_store_byte.default.
End WithCEnv.
End mm_store_byte.
Module mm_load_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8], u8)%ctype := SimpleC.EE.stdlib.glibc.memmove_bytes_h_program_spec.Specs.mm_load_byte.default.
End WithCEnv.
End mm_load_byte.
End Specs.

Module FnPtrSpec.
Module mm_copy_backward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mm_copy_backward" ) ) Specs.mm_copy_backward.default.
End WithCEnv.
End mm_copy_backward.
Module mm_copy_forward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mm_copy_forward" ) ) Specs.mm_copy_forward.default.
Definition direction_spec : Assertion :=
  func_ptr_spec ( &( "mm_copy_forward" ) ) Specs.mm_copy_forward.direction_spec.
End WithCEnv.
End mm_copy_forward.
Module mm_store_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.stdlib.glibc.memmove_bytes_h_program_spec.FnPtrSpec.mm_store_byte.default.
End WithCEnv.
End mm_store_byte.
Module mm_load_byte.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.stdlib.glibc.memmove_bytes_h_program_spec.FnPtrSpec.mm_load_byte.default.
End WithCEnv.
End mm_load_byte.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition mm_copy_forward_sig : FuncSig := ([ * u8;  * u8; u64], void)%ctype.

Definition mm_copy_forward_default : Snaive_C_Rules64.Spec mm_copy_forward_sig :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (dest <= src) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= dest) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.

Definition mm_copy_forward_direction_spec : Snaive_C_Rules64.Spec mm_copy_forward_sig :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * u8;  * u8; u64], void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ (mm_forward_ok src dest n ) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) )))
  (fun '((_ as dest), ((_ as src), (_ as n))) (_ : unit) =>
  ((UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.

End NamedFunctionSpecs.
