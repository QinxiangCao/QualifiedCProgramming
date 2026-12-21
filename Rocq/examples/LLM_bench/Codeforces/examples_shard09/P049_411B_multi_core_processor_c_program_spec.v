From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P049_411B_multi_core_processor_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.
Module Export ProgramPredicates := P049_411B_multi_core_processor_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * (CT_array (i32) (Some 105));  * i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (ins: (@list (@list Z))),
ALL (xrows: (@list (@list Z))),
HoareFun ([i32; i32; i32;  * (CT_array (i32) (Some 105));  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as x), (_ as lock))))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (Pre k ins ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (n * m ))) -> ((0 <= (Znth j ((@concat Z) (ins)) 0)) /\ ((Znth j ((@concat Z) (ins)) 0) <= k))) ”
  &&  “ (n = ((@Zlength (@list Z)) (ins))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i ins inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (xrows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@Zlength Z) ((Znth i xrows inhabitant))) = 105) /\ (((@sublist Z) (0) (m) ((Znth i xrows inhabitant))) = (Znth i ins inhabitant)))) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.undef_full lock n )))
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as x), (_ as lock))))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec k ins out ) ”
  &&  “ (((@Zlength Z) (out)) = n) ”
  &&  (IntArray2.full x n 105 xrows )
  **  (IntArray.full lock n out )))
  F.
End WithCEnv.
End solver.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void; i32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([ * void; i32; u32],  * void)%ctype
  (fun '((_ as dst), ((_ as c), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (c = 0) ”
  &&  (UCharArray.undef_full dst n )))
  (fun '((_ as dst), ((_ as c), (_ as n))) retval =>
  (“ (retval = dst) ”
  &&  (UCharArray.full dst n ((@repeat_Z Z) (0) (n)) )))
  F.
End WithCEnv.
End memset.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End WithCEnv.
End memset.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
