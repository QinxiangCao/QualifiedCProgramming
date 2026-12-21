From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P015_435A_queue_on_bus_stop_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib.
Module Export ProgramPredicates := P015_435A_queue_on_bus_stop_c_program.RecordPredicates(naive_C_Rules).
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
ALL (groups_data: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as groups), ((_ as n), (_ as capacity))) =>
  (“ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  (IntArray.full groups n groups_data )))
  (fun '((_ as groups), ((_ as n), (_ as capacity))) retval =>
  (“ (Spec capacity groups_data retval ) ”
  &&  (IntArray.full groups n groups_data )))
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
