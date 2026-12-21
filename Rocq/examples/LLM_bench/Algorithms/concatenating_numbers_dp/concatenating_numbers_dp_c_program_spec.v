From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp Require Export concatenating_numbers_dp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_lib.
Module Export ProgramPredicates := concatenating_numbers_dp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module concatenating_numbers_dp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
ALL (lens: (@list Z)),
ALL (flat: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32;  * i32],  * i32)%ctype
  (fun '((_ as numbers), ((_ as count), ((_ as number_width), ((_ as lengths), (_ as result))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (2 <= (Z.shiftl (1) (count))) ”
  &&  “ ((Z.shiftl (1) (count)) <= 1048576) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (flat = ((@concat Z) (rows))) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )))
  (fun '((_ as numbers), ((_ as count), ((_ as number_width), ((_ as lengths), (_ as result))))) retval =>
  (EX (output: (@list Z)) ,
  “ (retval = result) ”
  &&  “ (LargestConcatenation rows lens output ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.full result (sum (lens)) output )))
  F.
End WithCEnv.
End concatenating_numbers_dp.
Module compare_concatenated_order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
ALL (lens: (@list Z)),
ALL (flat: (@list Z)),
ALL (count: Z),
HoareFun ([ * i32;  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as numbers), ((_ as lengths), ((_ as number_width), ((_ as left), (_ as right))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= left) ”
  &&  “ (left < count) ”
  &&  “ (0 <= right) ”
  &&  “ (right < count) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (@list Z)) (rows)))))) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )))
  (fun '((_ as numbers), ((_ as lengths), ((_ as number_width), ((_ as left), (_ as right))))) retval =>
  (“ (ConcatCompareSignOutcome rows lens left right retval ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )))
  F.
End WithCEnv.
End compare_concatenated_order.
End Specs.

Module FnPtrSpec.
Module concatenating_numbers_dp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "concatenating_numbers_dp" ) ) Specs.concatenating_numbers_dp.default.
End WithCEnv.
End concatenating_numbers_dp.
Module compare_concatenated_order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "compare_concatenated_order" ) ) Specs.compare_concatenated_order.default.
End WithCEnv.
End compare_concatenated_order.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
