From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr Require Export quicksort_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib.
Module Export ProgramPredicates := quicksort_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module quicksort_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
((  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (( &( "compare_int" ) ))))))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End WithCEnv.
End quicksort_int.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * (fn (i32, i32) i32)], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32;  * (fn (i32, i32) i32)], void)%ctype
  (fun '((_ as arr), ((_ as n), (_ as cmp))) =>
((  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))))
  (fun '((_ as arr), ((_ as n), (_ as cmp))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
(  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp)))))
  F.
End WithCEnv.
End quicksort.
Module quicksort_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], void)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as left), ((_ as right), (_ as cmp))))) =>
((  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))))
  (fun '((_ as arr), ((_ as n), ((_ as left), ((_ as right), (_ as cmp))))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
(  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp)))))
  F.
End WithCEnv.
End quicksort_range.
Module partition.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (cmp0: Z),
HoareFun ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], i32)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as low), ((_ as high), (_ as cmp))))) =>
((  “ (cmp = cmp0) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (cmp0)))))
  (fun '((_ as arr), ((_ as n), ((_ as low), ((_ as high), (_ as cmp))))) retval =>
  (EX (l1: (@list Z)) ,
(  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ (partitioned_at l1 low high retval ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp0)))))
  F.
End WithCEnv.
End partition.
Module swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as arr), ((_ as i), (_ as j))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as i), (_ as j))) (_ : unit) =>
  ((IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth j l 0)) (l)))) )))
  F.
End WithCEnv.
End swap.
Module compare_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F.
End WithCEnv.
End compare_int.
End Specs.

Module FnPtrSpec.
Module quicksort_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_int" ) ) Specs.quicksort_int.default.
End WithCEnv.
End quicksort_int.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End WithCEnv.
End quicksort.
Module quicksort_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_range" ) ) Specs.quicksort_range.default.
End WithCEnv.
End quicksort_range.
Module partition.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition" ) ) Specs.partition.default.
End WithCEnv.
End partition.
Module swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.default.
End WithCEnv.
End swap.
Module compare_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "compare_int" ) ) Specs.compare_int.default.
End WithCEnv.
End compare_int.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
