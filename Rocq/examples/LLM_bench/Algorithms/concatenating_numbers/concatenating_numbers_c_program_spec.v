From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers Require Export concatenating_numbers_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_lib.
Module Export ProgramPredicates := concatenating_numbers_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module concatenating_numbers.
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
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (flat = ((@concat Z) (rows))) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )))
  (fun '((_ as numbers), ((_ as count), ((_ as number_width), ((_ as lengths), (_ as result))))) retval =>
  (EX (lens1: (@list Z))  (rows1: (@list (@list Z)))  (output: (@list Z)) ,
  “ (retval = result) ”
  &&  “ (LargestConcatenation rows lens output ) ”
  &&  (IntArray2.full numbers count number_width rows1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.full result (sum (lens)) output )))
  F.
End WithCEnv.
End concatenating_numbers.
Module quicksort_numbers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
ALL (lens: (@list Z)),
ALL (flat: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as numbers), ((_ as lengths), ((_ as count), ((_ as number_width), ((_ as low), (_ as high)))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= count) ”
  &&  “ ((-1) <= high) ”
  &&  “ (high < count) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )))
  (fun '((_ as numbers), ((_ as lengths), ((_ as count), ((_ as number_width), ((_ as low), (_ as high)))))) (_ : unit) =>
  (EX (rows1: (@list (@list Z)))  (lens1: (@list Z))  (flat1: (@list Z)) ,
  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens1 low high ) ”
  &&  “ (GreedySortedRange rows1 lens1 low high ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )))
  F.
End WithCEnv.
End quicksort_numbers.
End Specs.

Module FnPtrSpec.
Module concatenating_numbers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "concatenating_numbers" ) ) Specs.concatenating_numbers.default.
End WithCEnv.
End concatenating_numbers.
Module quicksort_numbers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_numbers" ) ) Specs.quicksort_numbers.default.
End WithCEnv.
End quicksort_numbers.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
