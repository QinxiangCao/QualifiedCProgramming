From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9870 Require Export p9870_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9870.p9870_lib.
Module Export ProgramPredicates := p9870_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module expansion_exists.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as left), ((_ as right), ((_ as left_length), (_ as right_length)))) =>
  (“ (1 <= left_length) ”
  &&  “ (left_length <= 500000) ”
  &&  “ (1 <= right_length) ”
  &&  “ (right_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < left_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < right_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys )))
  (fun '((_ as left), ((_ as right), ((_ as left_length), (_ as right_length)))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((ConstantSignExpansion xs ys )) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys ))
  (“ (retval = 1) ”
  &&  “ (ConstantSignExpansion xs ys ) ”
  &&  (IntArray.full left left_length xs )
  **  (IntArray.full right right_length ys ))))
  F.
End WithCEnv.
End expansion_exists.
Module ordered_expansion_exists.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as smaller), ((_ as larger), ((_ as smaller_length), (_ as larger_length)))) =>
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )))
  (fun '((_ as smaller), ((_ as larger), ((_ as smaller_length), (_ as larger_length)))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  (“ (retval = 1) ”
  &&  “ (LessPath xs ys 0 0 1 (smaller_length - 1 ) (larger_length - 1 ) ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))))
  F.
End WithCEnv.
End ordered_expansion_exists.
Module scan_less_path.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as smaller), ((_ as larger), ((_ as smaller_length), ((_ as larger_length), ((_ as first_row), ((_ as first_column), ((_ as last_row), ((_ as last_column), (_ as step))))))))) =>
  (“ (1 <= smaller_length) ”
  &&  “ (smaller_length <= 500000) ”
  &&  “ (1 <= larger_length) ”
  &&  “ (larger_length <= 500000) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < smaller_length)) -> ((0 <= ((@Znth Z) (index) (xs) (0))) /\ (((@Znth Z) (index) (xs) (0)) < 1000000000))) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < larger_length)) -> ((0 <= ((@Znth Z) (index) (ys) (0))) /\ (((@Znth Z) (index) (ys) (0)) < 1000000000))) ”
  &&  “ (0 <= first_row) ”
  &&  “ (first_row < smaller_length) ”
  &&  “ (0 <= last_row) ”
  &&  “ (last_row < smaller_length) ”
  &&  “ (0 <= first_column) ”
  &&  “ (first_column < larger_length) ”
  &&  “ (0 <= last_column) ”
  &&  “ (last_column < larger_length) ”
  &&  “ ((step * step ) = 1) ”
  &&  “ (0 <= (step * (last_row - first_row ) )) ”
  &&  “ (0 <= (step * (last_column - first_column ) )) ”
  &&  “ (DirectedExtremum xs smaller_length (-1) last_row ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys )))
  (fun '((_ as smaller), ((_ as larger), ((_ as smaller_length), ((_ as larger_length), ((_ as first_row), ((_ as first_column), ((_ as last_row), ((_ as last_column), (_ as step))))))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((LessPath xs ys first_row first_column step last_row last_column )) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))
  (“ (retval = 1) ”
  &&  “ (LessPath xs ys first_row first_column step last_row last_column ) ”
  &&  (IntArray.full smaller smaller_length xs )
  **  (IntArray.full larger larger_length ys ))))
  F.
End WithCEnv.
End scan_less_path.
Module extreme_position.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (data: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as values), ((_ as length), (_ as direction))) =>
  (“ (1 <= length) ”
  &&  “ (length <= 500000) ”
  &&  “ ((direction * direction ) = 1) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < length)) -> ((0 <= ((@Znth Z) (index) (data) (0))) /\ (((@Znth Z) (index) (data) (0)) < 1000000000))) ”
  &&  (IntArray.full values length data )))
  (fun '((_ as values), ((_ as length), (_ as direction))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (DirectedExtremum data length direction retval ) ”
  &&  (IntArray.full values length data )))
  F.
End WithCEnv.
End extreme_position.
End Specs.

Module FnPtrSpec.
Module expansion_exists.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "expansion_exists" ) ) Specs.expansion_exists.default.
End WithCEnv.
End expansion_exists.
Module ordered_expansion_exists.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ordered_expansion_exists" ) ) Specs.ordered_expansion_exists.default.
End WithCEnv.
End ordered_expansion_exists.
Module scan_less_path.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "scan_less_path" ) ) Specs.scan_less_path.default.
End WithCEnv.
End scan_less_path.
Module extreme_position.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "extreme_position" ) ) Specs.extreme_position.default.
End WithCEnv.
End extreme_position.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
