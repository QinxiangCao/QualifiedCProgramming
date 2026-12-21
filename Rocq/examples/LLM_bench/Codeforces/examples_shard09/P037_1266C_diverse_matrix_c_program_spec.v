From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P037_1266C_diverse_matrix_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib.
Module Export ProgramPredicates := P037_1266C_diverse_matrix_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32], i32)%ctype
  (fun '((_ as r), ((_ as c), (_ as m))) =>
  (“ (1 <= r) ”
  &&  “ (r <= 500) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 500) ”
  &&  (IntArray2.undef_full m r c )))
  (fun '((_ as r), ((_ as c), (_ as m))) retval =>
(orp
  (EX (out_spec: (@option (@list (@list Z))))  (matrix: (@list (@list Z))) ,
  “ (Spec r c out_spec ) ”
  &&  “ (out_spec = ((@Some (@list (@list Z))) (matrix))) ”
  &&  “ (retval = 1) ”
  &&  (IntArray2.full m r c matrix ))
  (EX (out_spec_2: (@option (@list (@list Z)))) ,
  “ (Spec r c out_spec_2 ) ”
  &&  “ (out_spec_2 = (@None (@list (@list Z)))) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.undef_full m r c ))))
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
