From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P026_2000D_right_left_wrong_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib.
Module Export ProgramPredicates := P026_2000D_right_left_wrong_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i8; i32;  * i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (directions: (@list Z)),
HoareFun ([ * i32;  * i8; i32;  * i64], i64)%ctype
  (fun '((_ as a), ((_ as s), ((_ as n), (_ as pre)))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i directions 0) = 76) \/ ((Znth i directions 0) = 82))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (directions)) = n) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.undef_full pre (n + 1 ) )))
  (fun '((_ as a), ((_ as s), ((_ as n), (_ as pre)))) retval =>
  (“ (Spec values directions retval ) ”
  &&  (IntArray.full a n values )
  **  (CharArray.full s n directions )
  **  (Int64Array.full_shape pre (n + 1 ) )))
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
