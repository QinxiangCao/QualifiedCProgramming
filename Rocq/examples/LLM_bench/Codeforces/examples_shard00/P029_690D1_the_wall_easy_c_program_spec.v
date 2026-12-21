From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P029_690D1_the_wall_easy_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib.
Module Export ProgramPredicates := P029_690D1_the_wall_easy_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i8) (Some 105)); i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (grid_data: (@list (@list Z))),
ALL (grid_mem: (@list (@list (@option Z)))),
HoareFun ([ * (CT_array (i8) (Some 105)); i32; i32], i32)%ctype
  (fun '((_ as grid), ((_ as r), (_ as c))) =>
  (“ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (((@Zlength (@list Z)) (grid_data)) = r) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < r)) -> (((@Zlength Z) ((Znth i grid_data inhabitant))) = c)) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < r)) /\ (0 <= j)) /\ (j < c)) -> ((((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 66) \/ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 46))) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )))
  (fun '((_ as grid), ((_ as r), (_ as c))) retval =>
  (“ (Spec r c grid_data retval ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )))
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
