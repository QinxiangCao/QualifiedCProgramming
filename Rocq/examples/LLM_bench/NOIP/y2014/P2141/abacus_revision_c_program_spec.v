From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2141 Require Export abacus_revision_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2141.abacus_revision_lib.
Module Export ProgramPredicates := abacus_revision_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module abacus.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@NoDup Z) l ) ”
  &&  “ (AbacusValues l ) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (retval = (AbacusCount (l) (n))) ”
  &&  (IntArray.full a n l )))
  F.
End WithCEnv.
End abacus.
Module abacus_has_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as target))) =>
  (“ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (AbacusValues l ) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as a), ((_ as n), (_ as target))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) <-> (HasTwoSum l target )) ”
  &&  (IntArray.full a n l )))
  F.
End WithCEnv.
End abacus_has_sum.
End Specs.

Module FnPtrSpec.
Module abacus.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "abacus" ) ) Specs.abacus.default.
End WithCEnv.
End abacus.
Module abacus_has_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "abacus_has_sum" ) ) Specs.abacus_has_sum.default.
End WithCEnv.
End abacus_has_sum.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
