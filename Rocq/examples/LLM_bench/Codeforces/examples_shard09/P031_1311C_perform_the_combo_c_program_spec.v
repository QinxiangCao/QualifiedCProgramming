From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P031_1311C_perform_the_combo_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.
Module Export ProgramPredicates := P031_1311C_perform_the_combo_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i32; i32;  * i64], void)%ctype :=
  fun F =>
ALL (text: (@list Z)),
ALL (tries: (@list Z)),
HoareFun ([ * i8; i32;  * i32; i32;  * i64], void)%ctype
  (fun '((_ as s), ((_ as n), ((_ as p), ((_ as m), (_ as cnt))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i tries 0)) /\ ((Znth i tries 0) < n))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (m = ((@Zlength Z) (tries))) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.undef_full cnt 26 )
  **  (Int64Array.undef_full ( &( "diff" ) ) (n + 1 ) )))
  (fun '((_ as s), ((_ as n), ((_ as p), ((_ as m), (_ as cnt))))) (_ : unit) =>
  (EX (out: (@list Z))  (diff_after: (@list Z)) ,
  “ (Spec text tries out ) ”
  &&  “ (((@Zlength Z) (diff_after)) = (n + 1 )) ”
  &&  (CharArray.full s n text )
  **  (IntArray.full p m tries )
  **  (Int64Array.full cnt 26 out )
  **  (Int64Array.full ( &( "diff" ) ) (n + 1 ) diff_after )))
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
  &&  “ (aligned_4 dst ) ”
  &&  (UCharArray.undef_full dst n )))
  (fun '((_ as dst), ((_ as c), (_ as n))) retval =>
  (“ (retval = dst) ”
  &&  “ (aligned_4 dst ) ”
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
