From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P058_1721D_maximum_and_c_program.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib.
Module Export ProgramPredicates := P058_1721D_maximum_and_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32;  * u32], u32)%ctype :=
  fun F =>
ALL (left: (@list Z)),
ALL (right: (@list Z)),
HoareFun ([ * u32;  * u32; i32;  * u32;  * u32], u32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as ka), (_ as kb))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824))) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )))
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as ka), (_ as kb))))) retval =>
  (“ (Spec left right retval ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )))
  F.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32;  * u32;  * u32], i32)%ctype :=
  fun F =>
ALL (left: (@list Z)),
ALL (right: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32;  * u32;  * u32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as mask), ((_ as ka), (_ as kb)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )))
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as mask), ((_ as ka), (_ as kb)))))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> (MaskFeasible left right mask )) ”
  &&  “ ((retval = 0) -> ~((MaskFeasible left right mask ))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )))
  F.
End WithCEnv.
End feasible.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * u32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  (UIntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  (UIntArray.full arr n l1 )))
  F.
End WithCEnv.
End quicksort.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "feasible" ) ) Specs.feasible.default.
End WithCEnv.
End feasible.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End WithCEnv.
End quicksort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
