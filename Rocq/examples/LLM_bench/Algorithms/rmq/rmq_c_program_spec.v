From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.rmq Require Export rmq_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_lib.
Module Export ProgramPredicates := rmq_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (st_l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as st), ((_ as n), ((_ as K), ((_ as left), (_ as right))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (STBuilt l st_l K n ) ”
  &&  (IntArray.full st (n * K ) st_l )))
  (fun '((_ as st), ((_ as n), ((_ as K), ((_ as left), (_ as right))))) retval =>
  (“ (RangeMaxValue l left (right + 1 ) retval ) ”
  &&  (IntArray.full st (n * K ) st_l )))
  F.
End WithCEnv.
End query.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (st0: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as K), (_ as st)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= K) ”
  &&  “ (K <= 30) ”
  &&  “ ((n * K ) <= 1000000) ”
  &&  “ (n < (Power2 (K))) ”
  &&  “ ((@Forall Z) (Z.le ((INT_MIN))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) l ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st0 )))
  (fun '((_ as arr), ((_ as n), ((_ as K), (_ as st)))) (_ : unit) =>
  (EX (st_l: (@list Z)) ,
  “ (STBuilt l st_l K n ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full st (n * K ) st_l )))
  F.
End WithCEnv.
End build.
End Specs.

Module FnPtrSpec.
Module query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "query" ) ) Specs.query.default.
End WithCEnv.
End query.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End WithCEnv.
End build.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
