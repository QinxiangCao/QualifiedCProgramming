From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1158 Require Export missile_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1158.missile_lib.
Module Export ProgramPredicates := missile_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module missile_interception.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32; i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32; i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as n), ((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), ((_ as bound), (_ as bucket))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= bound) ”
  &&  “ (bound <= 8000000) ”
  &&  “ ((-1000) <= x1) ”
  &&  “ (x1 <= 1000) ”
  &&  “ ((-1000) <= y1) ”
  &&  “ (y1 <= 1000) ”
  &&  “ ((-1000) <= x2) ”
  &&  “ (x2 <= 1000) ”
  &&  “ ((-1000) <= y2) ”
  &&  “ (y2 <= 1000) ”
  &&  “ (MissileInput xs ys x1 y1 x2 y2 n bound ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.undef_full bucket (bound + 1 ) )))
  (fun '((_ as x), ((_ as y), ((_ as n), ((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), ((_ as bound), (_ as bucket))))))))) retval =>
  (EX (buckets: (@list Z)) ,
  “ (MissileSpec xs ys x1 y1 x2 y2 retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full bucket (bound + 1 ) buckets )))
  F.
End WithCEnv.
End missile_interception.
Module squared_distance.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as center_x), (_ as center_y)))) =>
  (“ ((-1000) <= x) ”
  &&  “ (x <= 1000) ”
  &&  “ ((-1000) <= y) ”
  &&  “ (y <= 1000) ”
  &&  “ ((-1000) <= center_x) ”
  &&  “ (center_x <= 1000) ”
  &&  “ ((-1000) <= center_y) ”
  &&  “ (center_y <= 1000) ”
  &&  emp))
  (fun '((_ as x), ((_ as y), ((_ as center_x), (_ as center_y)))) retval =>
  (“ (retval = (SquaredDistance (x) (y) (center_x) (center_y))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 8000000) ”
  &&  emp))
  F.
End WithCEnv.
End squared_distance.
End Specs.

Module FnPtrSpec.
Module missile_interception.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "missile_interception" ) ) Specs.missile_interception.default.
End WithCEnv.
End missile_interception.
Module squared_distance.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "squared_distance" ) ) Specs.squared_distance.default.
End WithCEnv.
End squared_distance.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
