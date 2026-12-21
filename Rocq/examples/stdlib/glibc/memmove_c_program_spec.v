From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export memmove_c_program.
Require Import SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec.
Require Import SimpleC.EE.stdlib.glibc.memmove_bytes_h_program_spec.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Require Import SimpleC.EE.stdlib.glibc.memmove_contract_lib.
Module Export ProgramPredicates := memmove_c_program.RecordPredicates(Snaive_C_Rules64).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module memmove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition byte_memory_spec : Snaive_C_Rules64.Spec ([ * void;  * void; u64],  * void)%ctype :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.
Definition empty_copy : Snaive_C_Rules64.Spec ([ * void;  * void; u64],  * void)%ctype :=
  fun F =>
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (n = 0) ”
  &&  emp))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  emp))
  F.
Definition same_range : Snaive_C_Rules64.Spec ([ * void;  * void; u64],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (dest = src) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )))
  F.
Definition right_overlap : Snaive_C_Rules64.Spec ([ * void;  * void; u64],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (h: Z),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (dest = (src + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= src) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full (src + (n * sizeof(UCHAR))) h )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src h ((@sublist Z) (0) (h) (xs)) )
  **  (UCharArray.full dest n xs )))
  F.
Definition left_overlap : Snaive_C_Rules64.Spec ([ * void;  * void; u64],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (h: Z),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (src = (dest + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= dest) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.undef_full dest h )
  **  (UCharArray.full src n xs )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full dest n xs )
  **  (UCharArray.full (dest + (n * sizeof(UCHAR))) h ((@sublist Z) ((n - h )) (n) (xs)) )))
  F.
Definition separated : Snaive_C_Rules64.Spec ([ * void;  * void; u64],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  “ (0 <= dest) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full dest n )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.full dest n xs )))
  F.
End WithCEnv.
End memmove.
Module mm_copy_backward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8;  * u8; u64], void)%ctype := SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec.Specs.mm_copy_backward.default.
End WithCEnv.
End mm_copy_backward.
Module mm_copy_forward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u8;  * u8; u64], void)%ctype := SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec.Specs.mm_copy_forward.default.
Definition direction_spec : Snaive_C_Rules64.Spec ([ * u8;  * u8; u64], void)%ctype := SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec.Specs.mm_copy_forward.direction_spec.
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
Module memmove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition byte_memory_spec : Assertion :=
  func_ptr_spec ( &( "memmove" ) ) Specs.memmove.byte_memory_spec.
Definition empty_copy : Assertion :=
  func_ptr_spec ( &( "memmove" ) ) Specs.memmove.empty_copy.
Definition same_range : Assertion :=
  func_ptr_spec ( &( "memmove" ) ) Specs.memmove.same_range.
Definition right_overlap : Assertion :=
  func_ptr_spec ( &( "memmove" ) ) Specs.memmove.right_overlap.
Definition left_overlap : Assertion :=
  func_ptr_spec ( &( "memmove" ) ) Specs.memmove.left_overlap.
Definition separated : Assertion :=
  func_ptr_spec ( &( "memmove" ) ) Specs.memmove.separated.
End WithCEnv.
End memmove.
Module mm_copy_backward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec.FnPtrSpec.mm_copy_backward.default.
End WithCEnv.
End mm_copy_backward.
Module mm_copy_forward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec.FnPtrSpec.mm_copy_forward.default.
Definition direction_spec : Assertion := SimpleC.EE.stdlib.glibc.memmove_loops_h_program_spec.FnPtrSpec.mm_copy_forward.direction_spec.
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
Definition memmove_sig : FuncSig := ([ * void;  * void; u64],  * void)%ctype.

Definition memmove_byte_memory_spec : Snaive_C_Rules64.Spec memmove_sig :=
  fun F =>
ALL (b1: Z),
ALL (n1: Z),
ALL (b2: Z),
ALL (n2: Z),
ALL (m: mm_memory),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
(orp
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (n = 0) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))
  (“ (0 <= n) ”
  &&  “ (0 <= n1) ”
  &&  “ (0 <= n2) ”
  &&  “ (0 <= src) ”
  &&  “ ((src + (n * 1)) <= UINT64_MAX) ”
  &&  “ (0 <= dest) ”
  &&  “ ((dest + (n * 1)) <= UINT64_MAX) ”
  &&  “ (mm_separated b1 n1 b2 n2 ) ”
  &&  “ (mm_access m src dest n b1 n1 b2 n2 ) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) (m)) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) (m)) ))))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.mixed_full b1 n1 (mm_cells (b1) (n1) ((mm_snapshot (m) (src) (dest) (n)))) )
  **  (UCharArray.mixed_full b2 n2 (mm_cells (b2) (n2) ((mm_snapshot (m) (src) (dest) (n)))) )))
  F.

Definition memmove_empty_copy : Snaive_C_Rules64.Spec memmove_sig :=
  fun F =>
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (n = 0) ”
  &&  emp))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  emp))
  F.

Definition memmove_same_range : Snaive_C_Rules64.Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (dest = src) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )))
  F.

Definition memmove_right_overlap : Snaive_C_Rules64.Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
ALL (h: Z),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (dest = (src + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= src) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full (src + (n * sizeof(UCHAR))) h )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src h ((@sublist Z) (0) (h) (xs)) )
  **  (UCharArray.full dest n xs )))
  F.

Definition memmove_left_overlap : Snaive_C_Rules64.Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
ALL (h: Z),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 < h) ”
  &&  “ (h < n) ”
  &&  “ (src = (dest + (h * sizeof(UCHAR)))) ”
  &&  “ (0 <= dest) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  (UCharArray.undef_full dest h )
  **  (UCharArray.full src n xs )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full dest n xs )
  **  (UCharArray.full (dest + (n * sizeof(UCHAR))) h ((@sublist Z) ((n - h )) (n) (xs)) )))
  F.

Definition memmove_separated : Snaive_C_Rules64.Spec memmove_sig :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * void;  * void; u64],  * void)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (0 <= src) ”
  &&  “ (src <= (UINT64_MAX - n )) ”
  &&  “ (0 <= dest) ”
  &&  “ (dest <= (UINT64_MAX - n )) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.undef_full dest n )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (UCharArray.full src n xs )
  **  (UCharArray.full dest n xs )))
  F.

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
