From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.edit_strings Require Export edit_strings_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.edit_strings.edit_strings_lib.
Module Export ProgramPredicates := edit_strings_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module max_edit_string_matches.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (s1_l: (@list Z)),
ALL (s2_l: (@list Z)),
ALL (t1_l: (@list Z)),
ALL (t2_l: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as s1), ((_ as s2), ((_ as t1), ((_ as t2), (_ as n))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((@Forall Z) (Z.le (0)) s1_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1)) s1_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) s2_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1)) s2_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) t1_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1)) t1_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) t2_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1)) t2_l ) ”
  &&  (IntArray.full s1 n s1_l )
  **  (IntArray.full s2 n s2_l )
  **  (IntArray.full t1 n t1_l )
  **  (IntArray.full t2 n t2_l )))
  (fun '((_ as s1), ((_ as s2), ((_ as t1), ((_ as t2), (_ as n))))) retval =>
  (“ (EditStringsAnswer ((@map Z Z) ((Z.add (48))) (s1_l)) ((@map Z Z) ((Z.add (48))) (s2_l)) ((@map Z Z) ((Z.add (48))) (t1_l)) ((@map Z Z) ((Z.add (48))) (t2_l)) retval ) ”
  &&  (IntArray.full s1 n s1_l )
  **  (IntArray.full s2 n s2_l )
  **  (IntArray.full t1 n t1_l )
  **  (IntArray.full t2 n t2_l )))
  F.
End WithCEnv.
End max_edit_string_matches.
End Specs.

Module FnPtrSpec.
Module max_edit_string_matches.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "max_edit_string_matches" ) ) Specs.max_edit_string_matches.default.
End WithCEnv.
End max_edit_string_matches.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
