From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1034 Require Export P1034_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.
Module Export ProgramPredicates := P1034_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P1034.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
ALL (tags: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as labels), ((_ as n), (_ as k))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )))
  (fun '((_ as x), ((_ as y), ((_ as labels), ((_ as n), (_ as k))))) retval =>
  (“ (MinimumRectangleCoverArea xs ys k retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )))
  F.
End WithCEnv.
End P1034.
Module p1034_search.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
ALL (tags: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as labels), ((_ as n), ((_ as k), ((_ as pos), (_ as best))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )))
  (fun '((_ as x), ((_ as y), ((_ as labels), ((_ as n), ((_ as k), ((_ as pos), (_ as best))))))) retval =>
  (“ (AssignmentMinimum xs ys tags pos k k best retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )))
  F.
End WithCEnv.
End p1034_search.
Module p1034_evaluate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
ALL (tags: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as labels), ((_ as n), ((_ as len), (_ as k)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )))
  (fun '((_ as x), ((_ as y), ((_ as labels), ((_ as n), ((_ as len), (_ as k)))))) retval =>
  (“ (AssignmentEvaluation xs ys tags len k retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )))
  F.
End WithCEnv.
End p1034_evaluate.
Module p1034_bound.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (coords: (@list Z)),
ALL (tags: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as labels), ((_ as n), ((_ as len), ((_ as group), (_ as lower)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )))
  (fun '((_ as a), ((_ as labels), ((_ as n), ((_ as len), ((_ as group), (_ as lower)))))) retval =>
  (“ (GroupBound coords tags len group lower retval ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )))
  F.
End WithCEnv.
End p1034_bound.
End Specs.

Module FnPtrSpec.
Module P1034.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P1034" ) ) Specs.P1034.default.
End WithCEnv.
End P1034.
Module p1034_search.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "p1034_search" ) ) Specs.p1034_search.default.
End WithCEnv.
End p1034_search.
Module p1034_evaluate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "p1034_evaluate" ) ) Specs.p1034_evaluate.default.
End WithCEnv.
End p1034_evaluate.
Module p1034_bound.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "p1034_bound" ) ) Specs.p1034_bound.default.
End WithCEnv.
End p1034_bound.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
