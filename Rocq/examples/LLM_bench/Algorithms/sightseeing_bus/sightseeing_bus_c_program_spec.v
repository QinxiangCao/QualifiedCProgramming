From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus Require Export sightseeing_bus_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_lib.
Module Export ProgramPredicates := sightseeing_bus_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (dist: (@list Z)),
ALL (times: (@list Z)),
ALL (origins: (@list Z)),
ALL (destinations: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as d), ((_ as t), ((_ as a), (_ as b))))))) =>
  (“ (0 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10000) ”
  &&  “ (((@Zlength Z) (dist)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (times)) = m) ”
  &&  “ (((@Zlength Z) (origins)) = m) ”
  &&  “ (((@Zlength Z) (destinations)) = m) ”
  &&  “ ((@Forall Z) (Z.le (0)) dist ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dist ) ”
  &&  “ ((@Forall Z) (Z.le (0)) times ) ”
  &&  “ ((@Forall Z) (Z.ge (100000)) times ) ”
  &&  “ ((@Forall Z) (Z.le (1)) origins ) ”
  &&  “ ((@Forall Z) (Z.ge (n)) destinations ) ”
  &&  “ ((@Forall2 Z Z) Z.lt origins destinations ) ”
  &&  (IntArray.full d (n - 1 ) dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )))
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as d), ((_ as t), ((_ as a), (_ as b))))))) retval =>
  (EX (final_dist: (@list Z)) ,
  “ (SightseeingMinimumTotal n m k dist times origins destinations retval ) ”
  &&  (IntArray.full d (n - 1 ) final_dist )
  **  (IntArray.full t m times )
  **  (IntArray.full a m origins )
  **  (IntArray.full b m destinations )))
  F.
End WithCEnv.
End solve.
End Specs.

Module FnPtrSpec.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End WithCEnv.
End solve.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
