From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P009_275A_lights_out_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib.
Module Export ProgramPredicates := P009_275A_lights_out_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 3));  * (CT_array (i32) (Some 3))], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (g: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 3));  * (CT_array (i32) (Some 3))], void)%ctype
  (fun '((_ as press), (_ as out)) =>
  (“ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100)))) ”
  &&  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )))
  (fun '((_ as press), (_ as out)) (_ : unit) =>
  (EX (out_spec: (@list (@list Z))) ,
  “ (Spec g out_spec ) ”
  &&  (IntArray2.full press 3 3 g )
  **  (IntArray2.full out 3 3 out_spec )))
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
