From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5017 Require Export bus_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5017.bus_lib.
Module Export ProgramPredicates := bus_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module minimum_waiting_with_workspace.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i64;  * i64;  * i32;  * i64;  * i64], i64)%ctype :=
  fun F =>
ALL (arrivals: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i64;  * i64;  * i32;  * i64;  * i64], i64)%ctype
  (fun '((_ as n), ((_ as duration), ((_ as arrival), ((_ as times), ((_ as dp), ((_ as prefix_sum), ((_ as served), ((_ as hull_slope), (_ as hull_intercept))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (((@Zlength Z) (arrivals)) = n) ”
  &&  “ (1 <= duration) ”
  &&  “ (duration <= 100) ”
  &&  “ forall (student : Z), (((0 <= student) /\ (student < n)) -> ((0 <= ((@Znth Z) (student) (arrivals) (0))) /\ (((@Znth Z) (student) (arrivals) (0)) <= 4000000))) ”
  &&  (IntArray.full arrival n arrivals )
  **  (IntArray.undef_full times (n * duration ) )
  **  (Int64Array.undef_full dp (n * duration ) )
  **  (Int64Array.undef_full prefix_sum (n + 1 ) )
  **  (IntArray.undef_full served (n * duration ) )
  **  (Int64Array.undef_full hull_slope ((n * duration ) + 1 ) )
  **  (Int64Array.undef_full hull_intercept ((n * duration ) + 1 ) )))
  (fun '((_ as n), ((_ as duration), ((_ as arrival), ((_ as times), ((_ as dp), ((_ as prefix_sum), ((_ as served), ((_ as hull_slope), (_ as hull_intercept))))))))) retval =>
  (EX (final_arrivals: (@list Z)) ,
  “ (MinimumWaiting arrivals duration retval ) ”
  &&  “ (Permutation arrivals final_arrivals ) ”
  &&  (IntArray.full arrival n final_arrivals )
  **  (IntArray.undef_full times (n * duration ) )
  **  (Int64Array.undef_full dp (n * duration ) )
  **  (Int64Array.undef_full prefix_sum (n + 1 ) )
  **  (IntArray.undef_full served (n * duration ) )
  **  (Int64Array.undef_full hull_slope ((n * duration ) + 1 ) )
  **  (Int64Array.undef_full hull_intercept ((n * duration ) + 1 ) )))
  F.
End WithCEnv.
End minimum_waiting_with_workspace.
Module obsolete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64; i64; i64], i32)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64; i64; i64], i32)%ctype
  (fun '((_ as a_slope), ((_ as a_intercept), ((_ as b_slope), ((_ as b_intercept), ((_ as c_slope), (_ as c_intercept)))))) =>
  (“ ((-500) <= a_slope) ”
  &&  “ (a_slope <= 0) ”
  &&  “ ((-500) <= b_slope) ”
  &&  “ (b_slope <= 0) ”
  &&  “ ((-500) <= c_slope) ”
  &&  “ (c_slope <= 0) ”
  &&  “ (0 <= a_intercept) ”
  &&  “ (a_intercept <= 4000000000) ”
  &&  “ (0 <= b_intercept) ”
  &&  “ (b_intercept <= 4000000000) ”
  &&  “ (0 <= c_intercept) ”
  &&  “ (c_intercept <= 4000000000) ”
  &&  emp))
  (fun '((_ as a_slope), ((_ as a_intercept), ((_ as b_slope), ((_ as b_intercept), ((_ as c_slope), (_ as c_intercept)))))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (((b_intercept - a_intercept ) * (b_slope - c_slope ) ) >= ((c_intercept - b_intercept ) * (a_slope - b_slope ) )) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ (((b_intercept - a_intercept ) * (b_slope - c_slope ) ) < ((c_intercept - b_intercept ) * (a_slope - b_slope ) )) ”
  &&  emp)))
  F.
End WithCEnv.
End obsolete.
Module line_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i32], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i32], i64)%ctype
  (fun '((_ as line_slope), ((_ as line_intercept), (_ as time))) =>
  (“ ((-500) <= line_slope) ”
  &&  “ (line_slope <= 0) ”
  &&  “ (0 <= line_intercept) ”
  &&  “ (line_intercept <= 4000000000) ”
  &&  “ (0 <= time) ”
  &&  “ (time <= 4000099) ”
  &&  emp))
  (fun '((_ as line_slope), ((_ as line_intercept), (_ as time))) retval =>
  (“ (retval = ((line_slope * time ) + line_intercept )) ”
  &&  emp))
  F.
End WithCEnv.
End line_value.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (final_l: (@list Z)) ,
  “ (((@Zlength Z) (final_l)) = n) ”
  &&  “ (Permutation l final_l ) ”
  &&  “ (increasing final_l ) ”
  &&  (IntArray.full arr n final_l )))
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
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as left), (_ as right)))) (_ : unit) =>
  (EX (final_l: (@list Z)) ,
  “ (((@Zlength Z) (final_l)) = n) ”
  &&  “ (Permutation l final_l ) ”
  &&  “ (same_outside_range l final_l left right ) ”
  &&  “ (range_nondecreasing final_l left right ) ”
  &&  (IntArray.full arr n final_l )))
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
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as low), (_ as high)))) retval =>
  (EX (final_l: (@list Z)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (((@Zlength Z) (final_l)) = n) ”
  &&  “ (Permutation l final_l ) ”
  &&  “ (same_outside_range l final_l low high ) ”
  &&  “ (partitioned_at final_l low high retval ) ”
  &&  (IntArray.full arr n final_l )))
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
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (l)) <= n) ”
  &&  “ (n <= ((@Zlength Z) (l))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as i), (_ as j))) (_ : unit) =>
  (“ (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))))) = n) ”
  &&  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))) )))
  F.
End WithCEnv.
End swap.
End Specs.

Module FnPtrSpec.
Module minimum_waiting_with_workspace.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimum_waiting_with_workspace" ) ) Specs.minimum_waiting_with_workspace.default.
End WithCEnv.
End minimum_waiting_with_workspace.
Module obsolete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "obsolete" ) ) Specs.obsolete.default.
End WithCEnv.
End obsolete.
Module line_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "line_value" ) ) Specs.line_value.default.
End WithCEnv.
End line_value.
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
