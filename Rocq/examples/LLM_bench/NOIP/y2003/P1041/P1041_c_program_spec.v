From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1041 Require Export P1041_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1041.P1041_lib.
Module Export ProgramPredicates := P1041_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P1041.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (ds: (@list Z)),
ALL (ends: (@list Z)),
ALL (cs: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as depth), ((_ as subtree_end), ((_ as cuts), (_ as n)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ ((Znth 0 ds 0) = 0) ”
  &&  “ ((Znth 0 ends 0) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )))
  (fun '((_ as depth), ((_ as subtree_end), ((_ as cuts), (_ as n)))) retval =>
  (“ (MinimumInfectedCount ds ends n retval ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )))
  F.
End WithCEnv.
End P1041.
Module p1041_max_saved.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (ds: (@list Z)),
ALL (ends: (@list Z)),
ALL (cs: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as depth), ((_ as subtree_end), ((_ as cuts), ((_ as n), (_ as level))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )))
  (fun '((_ as depth), ((_ as subtree_end), ((_ as cuts), ((_ as n), (_ as level))))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= (n * (n - level ) )) ”
  &&  “ (BestFuture ds ends cs n level retval ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )))
  F.
End WithCEnv.
End p1041_max_saved.
End Specs.

Module FnPtrSpec.
Module P1041.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P1041" ) ) Specs.P1041.default.
End WithCEnv.
End P1041.
Module p1041_max_saved.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "p1041_max_saved" ) ) Specs.p1041_max_saved.default.
End WithCEnv.
End p1041_max_saved.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
