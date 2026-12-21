From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P006_38A_army_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_lib.
Module Export ProgramPredicates := P006_38A_army_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (years: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as d), ((_ as a), (_ as b))) =>
  (“ (2 <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ ((((@Zlength Z) (years)) + 1 ) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100))) ”
  &&  “ (1 <= a) ”
  &&  “ (a < b) ”
  &&  “ (b <= (((@Zlength Z) (years)) + 1 )) ”
  &&  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )))
  (fun '((_ as d), ((_ as a), (_ as b))) retval =>
  (“ (Spec (((@Zlength Z) (years)) + 1 ) years a b retval ) ”
  &&  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )))
  F.
End WithCEnv.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
