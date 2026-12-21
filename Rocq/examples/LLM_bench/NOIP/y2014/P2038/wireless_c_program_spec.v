From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2038 Require Export wireless_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2038.wireless_lib.
Module Export ProgramPredicates := wireless_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module wireless.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (lx: (@list Z)),
ALL (ly: (@list Z)),
ALL (lw: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as px), ((_ as py), ((_ as weight), ((_ as n), ((_ as d), ((_ as out_count), (_ as out_max))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)))
  (fun '((_ as px), ((_ as py), ((_ as weight), ((_ as n), ((_ as d), ((_ as out_count), (_ as out_max))))))) (_ : unit) =>
  (EX (ways: Z)  (best: Z) ,
  “ (WirelessSpec lx ly lw d ways best ) ”
  &&  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |-> ways)
  **  ((out_max) # Int  |-> best)))
  F.
End WithCEnv.
End wireless.
Module wireless_score.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (lx: (@list Z)),
ALL (ly: (@list Z)),
ALL (lw: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as px), ((_ as py), ((_ as weight), ((_ as n), ((_ as d), ((_ as x), (_ as y))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )))
  (fun '((_ as px), ((_ as py), ((_ as weight), ((_ as n), ((_ as d), ((_ as x), (_ as y))))))) retval =>
  (“ (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= (n * 1000000 )) ”
  &&  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )))
  F.
End WithCEnv.
End wireless_score.
End Specs.

Module FnPtrSpec.
Module wireless.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "wireless" ) ) Specs.wireless.default.
End WithCEnv.
End wireless.
Module wireless_score.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "wireless_score" ) ) Specs.wireless_score.default.
End WithCEnv.
End wireless_score.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
