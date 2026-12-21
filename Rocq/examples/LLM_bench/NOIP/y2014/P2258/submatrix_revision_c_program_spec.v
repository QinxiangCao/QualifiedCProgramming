From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2258 Require Export submatrix_revision_c_program.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2258.stdlib_h_program_spec.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2258.submatrix_revision_lib.
Module Export ProgramPredicates := submatrix_revision_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module submatrix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32;  * i32;  * i32;  * (CT_array (i32) (Some 16));  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (g: (@list (@list Z))),
ALL (rs0: (@list Z)),
ALL (vv0: (@list Z)),
ALL (hh0: (@list (@list Z))),
ALL (dd0: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32;  * i32;  * i32;  * (CT_array (i32) (Some 16));  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as r), ((_ as c), ((_ as rows), ((_ as vertical), ((_ as horizontal), (_ as dp))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh0)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16)) ”
  &&  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv0 )
  **  (IntArray2.full horizontal m 16 hh0 )
  **  (IntArray.full dp 272 dd0 )))
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as r), ((_ as c), ((_ as rows), ((_ as vertical), ((_ as horizontal), (_ as dp))))))))) retval =>
  (EX (rs: (@list Z))  (vv: (@list Z))  (hh: (@list (@list Z)))  (dd: (@list Z)) ,
  “ (SubmatrixSpec g n m r c retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 480000) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )))
  F.
End WithCEnv.
End submatrix.
Module submatrix_columns.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32;  * i32;  * i32;  * (CT_array (i32) (Some 16));  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (g: (@list (@list Z))),
ALL (rs0: (@list Z)),
ALL (vv0: (@list Z)),
ALL (hh0: (@list (@list Z))),
ALL (dd0: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32;  * i32;  * i32;  * (CT_array (i32) (Some 16));  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as r), ((_ as c), ((_ as rows), ((_ as vertical), ((_ as horizontal), (_ as dp))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh0)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16)) ”
  &&  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv0 )
  **  (IntArray2.full horizontal m 16 hh0 )
  **  (IntArray.full dp 272 dd0 )))
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as r), ((_ as c), ((_ as rows), ((_ as vertical), ((_ as horizontal), (_ as dp))))))))) retval =>
  (EX (vv: (@list Z))  (hh: (@list (@list Z)))  (dd: (@list Z)) ,
  “ (ColumnsMinimum g rs0 m c retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 480000) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )))
  F.
End WithCEnv.
End submatrix_columns.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.LLM_bench.NOIP.y2014.P2258.stdlib_h_program_spec.Specs.abs.default.
End WithCEnv.
End abs.
End Specs.

Module FnPtrSpec.
Module submatrix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "submatrix" ) ) Specs.submatrix.default.
End WithCEnv.
End submatrix.
Module submatrix_columns.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "submatrix_columns" ) ) Specs.submatrix_columns.default.
End WithCEnv.
End submatrix_columns.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.NOIP.y2014.P2258.stdlib_h_program_spec.FnPtrSpec.abs.default.
End WithCEnv.
End abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
