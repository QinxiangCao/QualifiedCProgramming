From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1006 Require Export notes_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1006.notes_lib.
Module Export ProgramPredicates := notes_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module note_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as m), ((_ as n), ((_ as grid), (_ as dp)))) =>
  (“ (2 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength Z) (a)) = (m * n )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (((r * n ) + c )) (a) (0))) /\ (((@Znth Z) (((r * n ) + c )) (a) (0)) <= 100))) ”
  &&  “ (((@Znth Z) (0) (a) (0)) = 0) ”
  &&  “ (((@Znth Z) (((m * n ) - 1 )) (a) (0)) = 0) ”
  &&  (IntArray.full grid (m * n ) a )
  **  (IntArray.undef_full dp ((((m + n ) - 1 ) * m ) * m ) )))
  (fun '((_ as m), ((_ as n), ((_ as grid), (_ as dp)))) retval =>
  (EX (d: (@list Z)) ,
  “ (NotesAnswer a m n retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 19600) ”
  &&  “ (((@Zlength Z) (a)) = (m * n )) ”
  &&  “ (((@Zlength Z) (d)) = ((((m + n ) - 1 ) * m ) * m )) ”
  &&  (IntArray.full grid (m * n ) a )
  **  (IntArray.full dp ((((m + n ) - 1 ) * m ) * m ) d )))
  F.
End WithCEnv.
End note_solve.
Module note_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (d: (@list Z)),
HoareFun ([i32; i32; i32; i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as m), ((_ as n), ((_ as t), ((_ as r1), ((_ as r2), ((_ as grid), (_ as dp))))))) =>
  (“ (2 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= ((m + n ) - 2 )) ”
  &&  “ (0 <= r1) ”
  &&  “ (r1 < m) ”
  &&  “ (0 <= r2) ”
  &&  “ (r2 < m) ”
  &&  “ (((@Zlength Z) (a)) = (m * n )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (((r * n ) + c )) (a) (0))) /\ (((@Znth Z) (((r * n ) + c )) (a) (0)) <= 100))) ”
  &&  “ (((@Znth Z) (0) (a) (0)) = 0) ”
  &&  “ (((@Znth Z) (((m * n ) - 1 )) (a) (0)) = 0) ”
  &&  “ (((@Zlength Z) (d)) = ((((m + n ) - 1 ) * m ) * m )) ”
  &&  “ (NotesTableProgress a d m n t 0 0 ) ”
  &&  (IntArray.full grid (m * n ) a )
  **  (IntArray.full dp ((((m + n ) - 1 ) * m ) * m ) d )))
  (fun '((_ as m), ((_ as n), ((_ as t), ((_ as r1), ((_ as r2), ((_ as grid), (_ as dp))))))) retval =>
  (“ (NotesCell a m n t r1 r2 retval ) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval <= (200 * t )) ”
  &&  “ (((@Zlength Z) (a)) = (m * n )) ”
  &&  “ (((@Zlength Z) (d)) = ((((m + n ) - 1 ) * m ) * m )) ”
  &&  (IntArray.full grid (m * n ) a )
  **  (IntArray.full dp ((((m + n ) - 1 ) * m ) * m ) d )))
  F.
End WithCEnv.
End note_value.
Module note_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((-1) <= a) ”
  &&  “ (a <= 19600) ”
  &&  “ ((-1) <= b) ”
  &&  “ (b <= 19600) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
(orp
  (“ (a >= b) ”
  &&  “ (retval = a) ”
  &&  emp)
  (“ (a < b) ”
  &&  “ (retval = b) ”
  &&  emp)))
  F.
End WithCEnv.
End note_max.
End Specs.

Module FnPtrSpec.
Module note_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "note_solve" ) ) Specs.note_solve.default.
End WithCEnv.
End note_solve.
Module note_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "note_value" ) ) Specs.note_value.default.
End WithCEnv.
End note_value.
Module note_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "note_max" ) ) Specs.note_max.default.
End WithCEnv.
End note_max.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
