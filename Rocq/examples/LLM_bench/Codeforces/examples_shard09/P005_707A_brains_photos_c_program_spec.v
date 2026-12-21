From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P005_707A_brains_photos_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P005_707A_brains_photos_lib.
Module Export ProgramPredicates := P005_707A_brains_photos_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (photo: (@list (@list Z))),
HoareFun ([ * i8; i32; i32], i32)%ctype
  (fun '((_ as px), ((_ as n), (_ as m))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (n = ((@Zlength (@list Z)) (photo))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i photo inhabitant))) = m)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> forall (j : Z), (((0 <= j) /\ (j < m)) -> (((((((Znth j (Znth i photo inhabitant) 0) = 67) \/ ((Znth j (Znth i photo inhabitant) 0) = 77)) \/ ((Znth j (Znth i photo inhabitant) 0) = 89)) \/ ((Znth j (Znth i photo inhabitant) 0) = 87)) \/ ((Znth j (Znth i photo inhabitant) 0) = 71)) \/ ((Znth j (Znth i photo inhabitant) 0) = 66)))) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )))
  (fun '((_ as px), ((_ as n), (_ as m))) retval =>
  (EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out retval ) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )))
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
