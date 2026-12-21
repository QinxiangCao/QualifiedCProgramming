From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P016_450A_jzzhu_and_children_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib.
Module Export ProgramPredicates := P016_450A_jzzhu_and_children_c_program.RecordPredicates(naive_C_Rules).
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
ALL (wants_data: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as wants), ((_ as n), (_ as m))) =>
  (“ (1 <= ((@Zlength Z) (wants_data))) ”
  &&  “ (((@Zlength Z) (wants_data)) <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (wants_data))) ”
  &&  (IntArray.full wants n wants_data )))
  (fun '((_ as wants), ((_ as n), (_ as m))) retval =>
  (“ (Spec m wants_data retval ) ”
  &&  (IntArray.full wants n wants_data )))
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
