From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.CDCL Require Export CDCL_qcp_compat_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Module Export ProgramPredicates := CDCL_qcp_compat_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module qcpsat_fatal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype :=
  fun F =>
HoareFun ([i32], void)%ctype
  (fun site =>
  (“ (0 = 1) ”
  &&  emp))
  (fun site (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End qcpsat_fatal.
Module qcpsat_free_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as row), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (IntArray.full row n l )))
  (fun '((_ as row), (_ as n)) (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End qcpsat_free_row.
Module qcpsat_alloc_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (0 < n) ”
  &&  “ (n < INT_MAX) ”
  &&  emp))
  (fun n retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval n )))
  F.
End WithCEnv.
End qcpsat_alloc_row.
End Specs.

Module FnPtrSpec.
Module qcpsat_fatal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qcpsat_fatal" ) ) Specs.qcpsat_fatal.default.
End WithCEnv.
End qcpsat_fatal.
Module qcpsat_free_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qcpsat_free_row" ) ) Specs.qcpsat_free_row.default.
End WithCEnv.
End qcpsat_free_row.
Module qcpsat_alloc_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qcpsat_alloc_row" ) ) Specs.qcpsat_alloc_row.default.
End WithCEnv.
End qcpsat_alloc_row.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
