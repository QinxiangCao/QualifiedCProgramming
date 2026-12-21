From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P025_1384A_common_prefixes_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib.
Module Export ProgramPredicates := P025_1384A_common_prefixes_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * (CT_array (i8) (Some 201))], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (prefix_lengths: (@list Z)),
HoareFun ([ * i32; i32;  * (CT_array (i8) (Some 201))], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i prefix_lengths 0)) /\ ((Znth i prefix_lengths 0) <= 50))) ”
  &&  “ (n = ((@Zlength Z) (prefix_lengths))) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.undef_full out (n + 1 ) 201 )))
  (fun '((_ as a), ((_ as n), (_ as out))) (_ : unit) =>
  (EX (out_spec: (@list (@list Z)))  (out_rows: (@list (@list Z))) ,
  “ (Spec prefix_lengths out_spec ) ”
  &&  “ (((@Zlength (@list Z)) (out_spec)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n + 1 ))) -> (((@Zlength Z) ((Znth i out_spec inhabitant))) = 200)) ”
  &&  “ (((@Zlength (@list Z)) (out_rows)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (n + 1 ))) -> ((Znth i out_rows inhabitant) = ((@app Z) ((Znth i out_spec inhabitant)) (((@cons Z) (0) ((@nil Z))))))) ”
  &&  (IntArray.full a n prefix_lengths )
  **  (CharArray2.full out (n + 1 ) 201 out_rows )))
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
