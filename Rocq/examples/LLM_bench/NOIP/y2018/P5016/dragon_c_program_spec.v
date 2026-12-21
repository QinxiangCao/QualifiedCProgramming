From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5016 Require Export dragon_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5016.dragon_lib.
Module Export ProgramPredicates := dragon_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module choose_camp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i64; i32; i32; i64; i64], i32)%ctype :=
  fun F =>
ALL (s: (@list Z)),
HoareFun ([i32;  * i64; i32; i32; i64; i64], i32)%ctype
  (fun '((_ as n), ((_ as soldiers), ((_ as middle), ((_ as first), ((_ as reinforcement), (_ as available)))))) =>
  (“ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 < middle) ”
  &&  “ (middle < n) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= reinforcement) ”
  &&  “ (reinforcement <= 1000000000) ”
  &&  “ (1 <= available) ”
  &&  “ (available <= 1000000000) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j <= n)) -> ((1 <= ((@Znth Z) (j) (s) (0))) /\ (((@Znth Z) (j) (s) (0)) <= 1000000000))) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )))
  (fun '((_ as n), ((_ as soldiers), ((_ as middle), ((_ as first), ((_ as reinforcement), (_ as available)))))) retval =>
  (“ (LeastGapCamp s n middle first reinforcement available n retval ) ”
  &&  (Int64Array.full soldiers (n + 1 ) s )))
  F.
End WithCEnv.
End choose_camp.
Module llabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ ((-INT64_MAX) <= x) ”
  &&  “ (x <= INT64_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End llabs.
End Specs.

Module FnPtrSpec.
Module choose_camp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "choose_camp" ) ) Specs.choose_camp.default.
End WithCEnv.
End choose_camp.
Module llabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "llabs" ) ) Specs.llabs.default.
End WithCEnv.
End llabs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
