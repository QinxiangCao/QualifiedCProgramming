From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2678 Require Export P2678_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib.
Module Export ProgramPredicates := P2678_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P2678.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (rocks: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as budget), (_ as length)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  (IntArray.full a (n + 2 ) rocks )))
  (fun '((_ as a), ((_ as n), ((_ as budget), (_ as length)))) retval =>
  (“ (JumpOptimum rocks budget retval ) ”
  &&  (IntArray.full a (n + 2 ) rocks )))
  F.
End WithCEnv.
End P2678.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (rocks: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as distance), (_ as budget)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (0 <= distance) ”
  &&  “ (distance <= 1000000000) ”
  &&  “ (distance <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  (IntArray.full a (n + 2 ) rocks )))
  (fun '((_ as a), ((_ as n), ((_ as distance), (_ as budget)))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((CanJump rocks budget distance )) ”
  &&  (IntArray.full a (n + 2 ) rocks ))
  (“ (retval <> 0) ”
  &&  “ (CanJump rocks budget distance ) ”
  &&  (IntArray.full a (n + 2 ) rocks ))))
  F.
End WithCEnv.
End feasible.
End Specs.

Module FnPtrSpec.
Module P2678.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P2678" ) ) Specs.P2678.default.
End WithCEnv.
End P2678.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "feasible" ) ) Specs.feasible.default.
End WithCEnv.
End feasible.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
