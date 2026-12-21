From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan Require Export money_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan.money_lib.
Module Export ProgramPredicates := money_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module essential_coins.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as coins)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ ((@NoDup Z) input ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000))) ”
  &&  (IntArray.full coins n input )
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )))
  (fun '((_ as n), (_ as coins)) retval =>
  (EX (sorted: (@list Z))  (table: (@list Z))  (limit: Z) ,
  “ (MinimumMoney input retval ) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (table)) = (limit + 1 )) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )))
  F.
End WithCEnv.
End essential_coins.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End WithCEnv.
End quicksort.
Module quicksort_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as left), (_ as right)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as left), (_ as right)))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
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
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as low), (_ as high)))) retval =>
  (EX (l1: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (Permutation l l1 ) ”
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
  (“ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l)) <= n) ”
  &&  “ (n <= ((@Zlength Z) (l))) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as i), (_ as j))) (_ : unit) =>
  (“ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))))) = n) ”
  &&  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))) )))
  F.
End WithCEnv.
End swap.
End Specs.

Module FnPtrSpec.
Module essential_coins.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "essential_coins" ) ) Specs.essential_coins.default.
End WithCEnv.
End essential_coins.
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
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
