From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1056 Require Export seating_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1056.seating_lib.
Module Export ProgramPredicates := seating_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module seat_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
HoareFun ([i32; i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as m), ((_ as n), ((_ as k), ((_ as l), ((_ as d), ((_ as pairs), ((_ as row), ((_ as col), ((_ as horizontal), (_ as vertical)))))))))) =>
  (“ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= k) ”
  &&  “ (k < m) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ (SeatValidPairs m n d ps ) ”
  &&  “ forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full row (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )))
  (fun '((_ as m), ((_ as n), ((_ as k), ((_ as l), ((_ as d), ((_ as pairs), ((_ as row), ((_ as col), ((_ as horizontal), (_ as vertical)))))))))) (_ : unit) =>
  (EX (rs: (@list Z))  (cs: (@list Z))  (hs: (@list Z))  (vs: (@list Z)) ,
  “ (SeatSpec m n k l d ps hs vs ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t)))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t)))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.full horizontal (m - 1 ) hs )
  **  (IntArray.full vertical (n - 1 ) vs )))
  F.
End WithCEnv.
End seat_solve.
Module seat_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (scores: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as k), ((_ as score), (_ as selected)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.undef_full selected n )))
  (fun '((_ as n), ((_ as k), ((_ as score), (_ as selected)))) (_ : unit) =>
  (EX (flags: (@list Z)) ,
  “ (SeatBestCuts scores k flags ) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.full selected n flags )))
  F.
End WithCEnv.
End seat_select.
Module seat_counts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as m), ((_ as n), ((_ as d), ((_ as pairs), ((_ as row), (_ as col)))))) =>
  (“ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ (SeatValidPairs m n d ps ) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full row (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )))
  (fun '((_ as m), ((_ as n), ((_ as d), ((_ as pairs), ((_ as row), (_ as col)))))) (_ : unit) =>
  (EX (rs: (@list Z))  (cs: (@list Z)) ,
  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )))
  F.
End WithCEnv.
End seat_counts.
End Specs.

Module FnPtrSpec.
Module seat_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "seat_solve" ) ) Specs.seat_solve.default.
End WithCEnv.
End seat_solve.
Module seat_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "seat_select" ) ) Specs.seat_select.default.
End WithCEnv.
End seat_select.
Module seat_counts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "seat_counts" ) ) Specs.seat_counts.default.
End WithCEnv.
End seat_counts.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
