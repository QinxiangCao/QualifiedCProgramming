From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.discretize Require Export discretize_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_lib.
Module Export ProgramPredicates := discretize_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module query_forward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (map_l: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as map), ((_ as map_size), (_ as target))) =>
  (“ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  (IntArray.full map map_size map_l )))
  (fun '((_ as map), ((_ as map_size), (_ as target))) retval =>
  (“ (query_forward_result map_l target retval ) ”
  &&  (IntArray.full map map_size map_l )))
  F.
End WithCEnv.
End query_forward.
Module discretize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (src_l: (@list Z)),
HoareFun ([ * i32; i32;  * i32], i32)%ctype
  (fun '((_ as src), ((_ as n), (_ as dest_map))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.undef_full dest_map n )))
  (fun '((_ as src), ((_ as n), (_ as dest_map))) retval =>
  (EX (out_l: (@list Z)) ,
  “ (discretize_result src_l out_l retval ) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n out_l )))
  F.
End WithCEnv.
End discretize.
Module int_array_quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End WithCEnv.
End int_array_quicksort.
Module quicksort_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as left), (_ as right)))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as left), (_ as right)))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (sorted_range l1 left right ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End WithCEnv.
End quicksort_range.
Module partition.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as low), (_ as high)))) =>
  (“ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as low), (_ as high)))) retval =>
  (EX (l1: (@list Z)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ (partitioned_at l1 low high retval ) ”
  &&  (IntArray.full arr n l1 )))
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
  ((IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))) )))
  F.
End WithCEnv.
End swap.
End Specs.

Module FnPtrSpec.
Module query_forward.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "query_forward" ) ) Specs.query_forward.default.
End WithCEnv.
End query_forward.
Module discretize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "discretize" ) ) Specs.discretize.default.
End WithCEnv.
End discretize.
Module int_array_quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "int_array_quicksort" ) ) Specs.int_array_quicksort.default.
End WithCEnv.
End int_array_quicksort.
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
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
