From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P056_65B_harry_potter_and_the_history_of_magic_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.
Module Export ProgramPredicates := P056_65B_harry_potter_and_the_history_of_magic_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (input_years: (@list Z)),
HoareFun ([ * i32; i32;  * i32], i32)%ctype
  (fun '((_ as years), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1000 <= (Znth i input_years 0)) /\ ((Znth i input_years 0) <= 9999))) ”
  &&  “ (n = ((@Zlength Z) (input_years))) ”
  &&  (IntArray.full years n input_years )
  **  (IntArray.full_shape out n )))
  (fun '((_ as years), ((_ as n), (_ as out))) retval =>
(orp
  (EX (result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec input_years ((@Some (@list Z)) (result)) ) ”
  &&  (IntArray.full out n result )
  **  (IntArray.full years n input_years ))
  (“ (retval = 0) ”
  &&  “ (Spec input_years (@None (@list Z)) ) ”
  &&  (IntArray.full_shape out n )
  **  (IntArray.full years n input_years ))))
  F.
End WithCEnv.
End solver.
Module next_year.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as y), (_ as prev)) =>
  (“ (1000 <= y) ”
  &&  “ (y <= 9999) ”
  &&  “ (1000 <= prev) ”
  &&  “ (prev <= 2011) ”
  &&  emp))
  (fun '((_ as y), (_ as prev)) retval =>
  (“ (NextYearResult y prev retval ) ”
  &&  emp))
  F.
End WithCEnv.
End next_year.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module next_year.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "next_year" ) ) Specs.next_year.default.
End WithCEnv.
End next_year.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
