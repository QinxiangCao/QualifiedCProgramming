From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export sum_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := sum_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module arr_sum_pointer.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End WithCEnv.
End arr_sum_pointer.
Module arr_sum_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (EX (l1: (@list Z)) ,
  “ (retval = (sum (l))) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i l1 0) = 0)) ”
  &&  (IntArray.full a n l1 )))
  F.
End WithCEnv.
End arr_sum_update.
Module arr_sum_which_implies.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End WithCEnv.
End arr_sum_which_implies.
Module arr_sum_for.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End WithCEnv.
End arr_sum_for.
Module arr_sum_do_while.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End WithCEnv.
End arr_sum_do_while.
Module arr_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End WithCEnv.
End arr_sum.
End Specs.

Module FnPtrSpec.
Module arr_sum_pointer.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_pointer" ) ) Specs.arr_sum_pointer.default.
End WithCEnv.
End arr_sum_pointer.
Module arr_sum_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_update" ) ) Specs.arr_sum_update.default.
End WithCEnv.
End arr_sum_update.
Module arr_sum_which_implies.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_which_implies" ) ) Specs.arr_sum_which_implies.default.
End WithCEnv.
End arr_sum_which_implies.
Module arr_sum_for.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_for" ) ) Specs.arr_sum_for.default.
End WithCEnv.
End arr_sum_for.
Module arr_sum_do_while.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_do_while" ) ) Specs.arr_sum_do_while.default.
End WithCEnv.
End arr_sum_do_while.
Module arr_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum" ) ) Specs.arr_sum.default.
End WithCEnv.
End arr_sum.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
