From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P017_753A_santa_claus_and_candies_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P017_753A_santa_claus_and_candies_lib.
Module Export ProgramPredicates := P017_753A_santa_claus_and_candies_c_program.RecordPredicates(naive_C_Rules).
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
  &&  “ (n <= 1000) ”
  &&  (IntArray.undef_full out n )))
  (fun '((_ as n), (_ as out)) retval =>
  (EX (out_spec: (@list Z)) ,
  “ (Spec n out_spec ) ”
  &&  “ (retval = ((@Zlength Z) (out_spec))) ”
  &&  (IntArray.full out ((@Zlength Z) (out_spec)) out_spec )
  **  (IntArray.undef_seg out ((@Zlength Z) (out_spec)) n )))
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
