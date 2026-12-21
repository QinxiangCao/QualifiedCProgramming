From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export IntPtrArray2D_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := IntPtrArray2D_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module max_fill.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as grid), ((_ as grid_rows), ((_ as grid_cols), (_ as capacity)))) =>
  (“ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols)) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1))) ”
  &&  (IntPtrArray2.full grid grid_rows rows )))
  (fun '((_ as grid), ((_ as grid_rows), ((_ as grid_cols), (_ as capacity)))) retval =>
  ((IntPtrArray2.full grid grid_rows rows )))
  F.
End WithCEnv.
End max_fill.
End Specs.

Module FnPtrSpec.
Module max_fill.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "max_fill" ) ) Specs.max_fill.default.
End WithCEnv.
End max_fill.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
