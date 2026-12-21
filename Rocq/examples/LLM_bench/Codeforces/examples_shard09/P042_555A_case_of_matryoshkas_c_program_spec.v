From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P042_555A_case_of_matryoshkas_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.
Module Export ProgramPredicates := P042_555A_case_of_matryoshkas_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (chains: (@list (@list Z))),
HoareFun ([i32;  * i32; i32; i32], i64)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as p)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n))) ”
  &&  “ (Pre n chains ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n))) ”
  &&  “ (k = ((@Zlength (@list Z)) (chains))) ”
  &&  “ (p = (usable_prefix (chains))) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )))
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as p)))) retval =>
  (“ (Spec n chains retval ) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )))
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
