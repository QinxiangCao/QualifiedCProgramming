From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2239 Require Export spiral_revision_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2239.spiral_revision_lib.
Module Export ProgramPredicates := spiral_revision_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module spiral.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as i), (_ as j))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 30000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  emp))
  (fun '((_ as n), ((_ as i), (_ as j))) retval =>
  (EX (g: (@list (@list Z))) ,
  “ (SpiralMatrix n g ) ”
  &&  “ (retval = (SpiralValue (g) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> (retval = (SpiralValue (h) (i) (j)))) ”
  &&  emp))
  F.
End WithCEnv.
End spiral.
End Specs.

Module FnPtrSpec.
Module spiral.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "spiral" ) ) Specs.spiral.default.
End WithCEnv.
End spiral.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
