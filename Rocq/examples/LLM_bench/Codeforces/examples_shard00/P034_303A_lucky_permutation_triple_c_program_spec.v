From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P034_303A_lucky_permutation_triple_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib.
Module Export ProgramPredicates := P034_303A_lucky_permutation_triple_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (IntArray.undef_full out (3 * n ) )))
  (fun '((_ as n), (_ as out)) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (Spec n (@None (((@list Z) * (@list Z)) * (@list Z))) ) ”
  &&  (IntArray.undef_full out (3 * n ) ))
  (EX (a: (@list Z))  (b: (@list Z))  (c: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec n ((@Some (((@list Z) * (@list Z)) * (@list Z))) (((@pair ((@list Z) * (@list Z)) (@list Z)) (((@pair (@list Z) (@list Z)) (a) (b))) (c)))) ) ”
  &&  (IntArray.full out (3 * n ) ((@app Z) (a) (((@app Z) (b) (c)))) ))))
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
