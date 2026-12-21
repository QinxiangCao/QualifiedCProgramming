From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1097 Require Export P1097_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1097.P1097_lib.
Module Export ProgramPredicates := P1097_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_frequencies.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
ALL (old_distinct: (@list Z)),
ALL (old_counts: (@list Z)),
HoareFun ([ * i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as values), ((_ as n), ((_ as distinct), (_ as counts)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((DistinctValueCount (input)) <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (1500000000)) input ) ”
  &&  (IntArray.full values n input )
  **  (IntArray.full distinct n old_distinct )
  **  (IntArray.full counts n old_counts )))
  (fun '((_ as values), ((_ as n), ((_ as distinct), (_ as counts)))) retval =>
  (EX (sorted: (@list Z))  (keys: (@list Z))  (frequencies: (@list Z)) ,
  “ (1 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ (FrequencyTable input ((@sublist Z) (0) (retval) (keys)) ((@sublist Z) (0) (retval) (frequencies)) ) ”
  &&  (IntArray.full values n sorted )
  **  (IntArray.full distinct n keys )
  **  (IntArray.full counts n frequencies )))
  F.
End WithCEnv.
End count_frequencies.
Module sort_values.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (initial: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as values), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  (IntArray.full values n initial )))
  (fun '((_ as values), (_ as n)) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation initial sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  (IntArray.full values n sorted )))
  F.
End WithCEnv.
End sort_values.
Module sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (initial: (@list Z)),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as values), ((_ as root), (_ as end_))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= root) ”
  &&  “ (root < end_) ”
  &&  “ (end_ <= n) ”
  &&  “ (SiftReady initial root end_ root ) ”
  &&  (IntArray.full values n initial )))
  (fun '((_ as values), ((_ as root), (_ as end_))) (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (Permutation initial after ) ”
  &&  “ (HeapRange after root end_ ) ”
  &&  “ ((OrderedSuffix initial end_ ) -> (OrderedSuffix after end_ )) ”
  &&  (IntArray.full values n after )))
  F.
End WithCEnv.
End sift_down.
End Specs.

Module FnPtrSpec.
Module count_frequencies.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_frequencies" ) ) Specs.count_frequencies.default.
End WithCEnv.
End count_frequencies.
Module sort_values.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_values" ) ) Specs.sort_values.default.
End WithCEnv.
End sort_values.
Module sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sift_down" ) ) Specs.sift_down.default.
End WithCEnv.
End sift_down.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
