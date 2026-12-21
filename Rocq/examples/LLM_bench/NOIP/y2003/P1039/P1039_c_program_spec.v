From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1039 Require Export P1039_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1039.P1039_lib.
Module Export ProgramPredicates := P1039_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P1039.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 3)); i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 3)); i32; i32; i32], i32)%ctype
  (fun '((_ as statements), ((_ as statement_count), ((_ as person_count), (_ as liar_count)))) =>
  (“ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )))
  (fun '((_ as statements), ((_ as statement_count), ((_ as person_count), (_ as liar_count)))) retval =>
  (“ (DetectiveResult rows person_count liar_count person_count retval ) ”
  &&  (IntArray2.full statements statement_count 3 rows )))
  F.
End WithCEnv.
End P1039.
Module p1039_is_possible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 3)); i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 3)); i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as statements), ((_ as statement_count), ((_ as person_count), ((_ as liar_count), ((_ as guilty), (_ as day)))))) =>
  (“ (0 <= statement_count) ”
  &&  “ (statement_count <= 100) ”
  &&  “ (1 <= person_count) ”
  &&  “ (person_count <= 20) ”
  &&  “ (0 <= liar_count) ”
  &&  “ (liar_count <= person_count) ”
  &&  “ (0 <= guilty) ”
  &&  “ (guilty < person_count) ”
  &&  “ (0 <= day) ”
  &&  “ (day < 7) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < statement_count)) -> ((((((0 <= (Znth 0 (Znth i rows inhabitant) 0)) /\ ((Znth 0 (Znth i rows inhabitant) 0) < person_count)) /\ (0 <= (Znth 1 (Znth i rows inhabitant) 0))) /\ ((Znth 1 (Znth i rows inhabitant) 0) <= 2)) /\ (0 <= (Znth 2 (Znth i rows inhabitant) 0))) /\ ((((Znth 1 (Znth i rows inhabitant) 0) = 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < 7)) \/ (((Znth 1 (Znth i rows inhabitant) 0) <> 2) /\ ((Znth 2 (Znth i rows inhabitant) 0) < person_count))))) ”
  &&  (IntArray2.full statements statement_count 3 rows )))
  (fun '((_ as statements), ((_ as statement_count), ((_ as person_count), ((_ as liar_count), ((_ as guilty), (_ as day)))))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (FeasibleWorld rows person_count liar_count guilty day ) ”
  &&  (IntArray2.full statements statement_count 3 rows ))
  (“ (retval = 0) ”
  &&  “ ~((FeasibleWorld rows person_count liar_count guilty day )) ”
  &&  (IntArray2.full statements statement_count 3 rows ))))
  F.
End WithCEnv.
End p1039_is_possible.
End Specs.

Module FnPtrSpec.
Module P1039.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P1039" ) ) Specs.P1039.default.
End WithCEnv.
End P1039.
Module p1039_is_possible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "p1039_is_possible" ) ) Specs.p1039_is_possible.default.
End WithCEnv.
End p1039_is_possible.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
