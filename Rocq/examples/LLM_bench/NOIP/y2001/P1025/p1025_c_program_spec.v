From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1025 Require Export p1025_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib.
Module Export ProgramPredicates := p1025_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_partitions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as n), (_ as k)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 6) ”
  &&  emp))
  (fun '((_ as n), (_ as k)) retval =>
  (“ (PartitionCount n k retval ) ”
  &&  emp))
  F.
End WithCEnv.
End count_partitions.
End Specs.

Module FnPtrSpec.
Module count_partitions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_partitions" ) ) Specs.count_partitions.default.
End WithCEnv.
End count_partitions.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
