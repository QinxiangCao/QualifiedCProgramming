From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1051 Require Export p1051_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1051.p1051_lib.
Module Export ProgramPredicates := p1051_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module scholarship_summary.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 5));  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([i32;  * (CT_array (i32) (Some 5));  * i32;  * i32], i32)%ctype
  (fun '((_ as count), ((_ as records), ((_ as highest), (_ as total)))) =>
  (EX (winner: Z) ,
  “ (1 <= count) ”
  &&  “ (count <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (((((((((((((@Zlength Z) ((Znth k rows inhabitant))) = 5) /\ (0 <= (Znth 0 (Znth k rows inhabitant) 0))) /\ ((Znth 0 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 1 (Znth k rows inhabitant) 0))) /\ ((Znth 1 (Znth k rows inhabitant) 0) <= 100)) /\ (0 <= (Znth 2 (Znth k rows inhabitant) 0))) /\ ((Znth 2 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 3 (Znth k rows inhabitant) 0))) /\ ((Znth 3 (Znth k rows inhabitant) 0) <= 1)) /\ (0 <= (Znth 4 (Znth k rows inhabitant) 0))) /\ ((Znth 4 (Znth k rows inhabitant) 0) <= 10))) ”
  &&  “ (0 <= winner) ”
  &&  “ (winner < count) ”
  &&  “ (0 < (scholarship ((Znth 0 (Znth winner rows inhabitant) 0)) ((Znth 1 (Znth winner rows inhabitant) 0)) ((Znth 2 (Znth winner rows inhabitant) 0)) ((Znth 3 (Znth winner rows inhabitant) 0)) ((Znth 4 (Znth winner rows inhabitant) 0)))) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |->_)
  **  ((total) # Int  |->_)))
  (fun '((_ as count), ((_ as records), ((_ as highest), (_ as total)))) retval =>
  (EX (highest_award: Z)  (total_award: Z) ,
  “ (ScholarshipSummary rows count retval highest_award total_award ) ”
  &&  (IntArray2.full records count 5 rows )
  **  ((highest) # Int  |-> highest_award)
  **  ((total) # Int  |-> total_award)))
  F.
End WithCEnv.
End scholarship_summary.
Module scholarship_amount.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as final_score), ((_ as class_score), ((_ as is_cadre), ((_ as is_western), (_ as paper_count))))) =>
  (“ (0 <= final_score) ”
  &&  “ (final_score <= 100) ”
  &&  “ (0 <= class_score) ”
  &&  “ (class_score <= 100) ”
  &&  “ (0 <= is_cadre) ”
  &&  “ (is_cadre <= 1) ”
  &&  “ (0 <= is_western) ”
  &&  “ (is_western <= 1) ”
  &&  “ (0 <= paper_count) ”
  &&  “ (paper_count <= 10) ”
  &&  emp))
  (fun '((_ as final_score), ((_ as class_score), ((_ as is_cadre), ((_ as is_western), (_ as paper_count))))) retval =>
  (“ (retval = (scholarship (final_score) (class_score) (is_cadre) (is_western) (paper_count))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 15850) ”
  &&  emp))
  F.
End WithCEnv.
End scholarship_amount.
End Specs.

Module FnPtrSpec.
Module scholarship_summary.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "scholarship_summary" ) ) Specs.scholarship_summary.default.
End WithCEnv.
End scholarship_summary.
Module scholarship_amount.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "scholarship_amount" ) ) Specs.scholarship_amount.default.
End WithCEnv.
End scholarship_amount.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
