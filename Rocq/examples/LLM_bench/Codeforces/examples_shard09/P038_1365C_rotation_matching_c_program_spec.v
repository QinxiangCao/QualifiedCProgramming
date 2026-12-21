From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P038_1365C_rotation_matching_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.
Module Export ProgramPredicates := P038_1365C_rotation_matching_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (b: (@list Z)),
HoareFun ([ * i32;  * i32; i32;  * i32], i32)%ctype
  (fun '((_ as pa), ((_ as pb), ((_ as n), (_ as cnt)))) =>
  (EX (pa_spec: (@list Z))  (pb_spec: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n))) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (((@Zlength Z) (pa_spec)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pb_spec)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i))) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.undef_full cnt n )))
  (fun '((_ as pa), ((_ as pb), ((_ as n), (_ as cnt)))) retval =>
  (EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z)) ,
  “ (Spec a b retval ) ”
  &&  “ (((@Zlength Z) (pa_spec_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pb_spec_2)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec_2 0) = i) /\ ((Znth (Znth i b 0) pb_spec_2 0) = i))) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full_shape cnt n )))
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
