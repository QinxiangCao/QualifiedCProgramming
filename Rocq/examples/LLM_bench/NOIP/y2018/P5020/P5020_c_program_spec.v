From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020 Require Export P5020_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib.
Module Export ProgramPredicates := P5020_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P5020.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as work))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@NoDup Z) input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) input ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.full_shape work 25001 )))
  (fun '((_ as a), ((_ as n), (_ as work))) retval =>
  (“ (MinimumMoneyTypes input retval ) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape work 25001 )))
  F.
End WithCEnv.
End P5020.
Module sort_coins.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) input ) ”
  &&  (IntArray.full a n input )))
  (fun '((_ as a), (_ as n)) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ ((@Forall Z) (Z.le (1)) sorted ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) sorted ) ”
  &&  (IntArray.full a n sorted )))
  F.
End WithCEnv.
End sort_coins.
End Specs.

Module FnPtrSpec.
Module P5020.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P5020" ) ) Specs.P5020.default.
End WithCEnv.
End P5020.
Module sort_coins.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_coins" ) ) Specs.sort_coins.default.
End WithCEnv.
End sort_coins.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
