From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P073_1799D2_hot_start_up_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P073_1799D2_hot_start_up_lib.
Module Export ProgramPredicates := P073_1799D2_hot_start_up_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i64;  * i64;  * i64], i64)%ctype :=
  fun F =>
ALL (prog: (@list Z)),
ALL (cold_costs: (@list Z)),
ALL (hot_costs: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i64;  * i64;  * i64], i64)%ctype
  (fun '((_ as a), ((_ as n), ((_ as k), ((_ as cold), ((_ as hot), (_ as d)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i prog 0)) /\ ((Znth i prog 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < k)) -> (((1 <= (Znth i hot_costs 0)) /\ ((Znth i hot_costs 0) <= (Znth i cold_costs 0))) /\ ((Znth i cold_costs 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (prog))) ”
  &&  “ (k = ((@Zlength Z) (cold_costs))) ”
  &&  “ (((@Zlength Z) (hot_costs)) = k) ”
  &&  (IntArray.full a n prog )
  **  (Int64Array.full cold (k + 1 ) ((@cons Z) (0) (cold_costs)) )
  **  (Int64Array.full hot (k + 1 ) ((@cons Z) (0) (hot_costs)) )
  **  (Int64Array.undef_full d (k + 1 ) )))
  (fun '((_ as a), ((_ as n), ((_ as k), ((_ as cold), ((_ as hot), (_ as d)))))) retval =>
  (“ (Spec prog cold_costs hot_costs retval ) ”
  &&  (IntArray.full a n prog )
  **  (Int64Array.full cold (k + 1 ) ((@cons Z) (0) (cold_costs)) )
  **  (Int64Array.full hot (k + 1 ) ((@cons Z) (0) (hot_costs)) )
  **  (Int64Array.full_shape d (k + 1 ) )))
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
