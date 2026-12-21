From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P021_602A_two_bases_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_lib.
Module Export ProgramPredicates := P021_602A_two_bases_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32; i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (x_digits: (@list Z)),
ALL (y_digits: (@list Z)),
HoareFun ([i32; i32;  * i32; i32;  * i32; i32], i32)%ctype
  (fun '((_ as bx), ((_ as basey), ((_ as x), ((_ as n), ((_ as y), (_ as m)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10) ”
  &&  “ (2 <= bx) ”
  &&  “ (bx <= 40) ”
  &&  “ (2 <= basey) ”
  &&  “ (basey <= 40) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey))) ”
  &&  “ (Pre bx basey x_digits y_digits ) ”
  &&  “ (n = ((@Zlength Z) (x_digits))) ”
  &&  “ (m = ((@Zlength Z) (y_digits))) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )))
  (fun '((_ as bx), ((_ as basey), ((_ as x), ((_ as n), ((_ as y), (_ as m)))))) retval =>
  (“ (Spec bx basey x_digits y_digits retval ) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )))
  F.
End WithCEnv.
End solver.
Module numeral_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (digits: (@list Z)),
HoareFun ([ * i32; i32; i32], i64)%ctype
  (fun '((_ as d), ((_ as n), (_ as b))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b))) ”
  &&  (IntArray.full d n digits )))
  (fun '((_ as d), ((_ as n), (_ as b))) retval =>
  (“ (retval = (numeral (b) (digits))) ”
  &&  (IntArray.full d n digits )))
  F.
End WithCEnv.
End numeral_value.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module numeral_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "numeral_value" ) ) Specs.numeral_value.default.
End WithCEnv.
End numeral_value.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
