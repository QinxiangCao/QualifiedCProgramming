From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1040 Require Export P1040_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1040.P1040_lib.
Module Export ProgramPredicates := P1040_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P1040.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * (CT_array (u32) (Some 30));  * (CT_array (i32) (Some 30));  * i32], u32)%ctype :=
  fun F =>
ALL (ws: (@list Z)),
ALL (ss: (@list (@list Z))),
ALL (rs: (@list (@list Z))),
ALL (os: (@list Z)),
HoareFun ([ * i32; i32;  * (CT_array (u32) (Some 30));  * (CT_array (i32) (Some 30));  * i32], u32)%ctype
  (fun '((_ as weight), ((_ as n), ((_ as score), ((_ as root), (_ as order))))) =>
  (“ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )))
  (fun '((_ as weight), ((_ as n), ((_ as score), ((_ as root), (_ as order))))) retval =>
  (EX (scores: (@list (@list Z)))  (roots: (@list (@list Z)))  (out: (@list Z)) ,
  “ (MaximumBinaryTreeScore ws n retval ((@sublist Z) (1) ((n + 1 )) (out)) ) ”
  &&  (UIntArray2.full score 30 30 scores )
  **  (IntArray2.full root 30 30 roots )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 out )))
  F.
End WithCEnv.
End P1040.
Module p1040_preorder.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 30));  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (rs: (@list (@list Z))),
ALL (old: (@list Z)),
HoareFun ([ * (CT_array (i32) (Some 30));  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as root), ((_ as order), ((_ as left), ((_ as right), (_ as pos))))) =>
  (“ (1 <= left) ”
  &&  “ (left <= (right + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < 30) ”
  &&  “ (1 <= pos) ”
  &&  “ ((((pos + right ) - left ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs left right ) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 old )))
  (fun '((_ as root), ((_ as order), ((_ as left), ((_ as right), (_ as pos))))) retval =>
  (EX (out: (@list Z)) ,
  “ (retval = (((pos + right ) - left ) + 1 )) ”
  &&  “ (WrittenPreorder rs old out left right pos ) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )))
  F.
End WithCEnv.
End p1040_preorder.
End Specs.

Module FnPtrSpec.
Module P1040.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P1040" ) ) Specs.P1040.default.
End WithCEnv.
End P1040.
Module p1040_preorder.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "p1040_preorder" ) ) Specs.p1040_preorder.default.
End WithCEnv.
End p1040_preorder.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
