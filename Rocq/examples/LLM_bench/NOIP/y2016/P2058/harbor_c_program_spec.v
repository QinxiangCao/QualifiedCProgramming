From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2058 Require Export harbor_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2058.harbor_lib.
Module Export ProgramPredicates := harbor_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module harbor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (st: (@list Z)),
ALL (se: (@list Z)),
ALL (pt: (@list Z)),
ALL (co: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as total), ((_ as ship_time), ((_ as ship_end), ((_ as passenger_time), ((_ as country), ((_ as frequency), (_ as answer)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 300000) ”
  &&  “ (Pre n total st se pt co ) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b < n)) -> ((1 <= ((@Znth Z) (b) (st) (0))) /\ (((@Znth Z) (b) (st) (0)) <= 1000000000))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < total)) -> ((((1 <= ((@Znth Z) (p) (pt) (0))) /\ (((@Znth Z) (p) (pt) (0)) <= 1000000000)) /\ (1 <= ((@Znth Z) (p) (co) (0)))) /\ (((@Znth Z) (p) (co) (0)) <= 100000))) ”
  &&  “ forall (b : Z), (((0 <= b) /\ (b <= n)) -> ((0 <= ((@Znth Z) (b) (se) (0))) /\ (((@Znth Z) (b) (se) (0)) <= total))) ”
  &&  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.undef_full frequency 100001 )
  **  (IntArray.undef_full answer n )))
  (fun '((_ as n), ((_ as total), ((_ as ship_time), ((_ as ship_end), ((_ as passenger_time), ((_ as country), ((_ as frequency), (_ as answer)))))))) (_ : unit) =>
  (EX (fl: (@list Z))  (al: (@list Z)) ,
  “ (Spec st pt co al ) ”
  &&  (IntArray.full ship_time n st )
  **  (IntArray.full ship_end (n + 1 ) se )
  **  (IntArray.full passenger_time total pt )
  **  (IntArray.full country total co )
  **  (IntArray.full frequency 100001 fl )
  **  (IntArray.full answer n al )))
  F.
End WithCEnv.
End harbor.
End Specs.

Module FnPtrSpec.
Module harbor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "harbor" ) ) Specs.harbor.default.
End WithCEnv.
End harbor.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
