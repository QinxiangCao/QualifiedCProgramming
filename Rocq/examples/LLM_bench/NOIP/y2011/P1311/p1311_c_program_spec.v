From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Export p1311_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1311.p1311_lib.
Module Export ProgramPredicates := p1311_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module hotel_pairs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (colors: (@list Z)),
ALL (prices: (@list Z)),
ALL (old_total: (@list Z)),
ALL (old_bad: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype
  (fun '((_ as n), ((_ as k), ((_ as p), ((_ as color), ((_ as price), ((_ as total), (_ as bad))))))) =>
  (“ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k old_total )
  **  (IntArray.full bad k old_bad )))
  (fun '((_ as n), ((_ as k), ((_ as p), ((_ as color), ((_ as price), ((_ as total), (_ as bad))))))) retval =>
  (EX (totals: (@list Z))  (suffix: (@list Z)) ,
  “ (retval = (p1311_pairs (colors) (prices) (p) (n))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 19999900000) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )))
  F.
End WithCEnv.
End hotel_pairs.
End Specs.

Module FnPtrSpec.
Module hotel_pairs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hotel_pairs" ) ) Specs.hotel_pairs.default.
End WithCEnv.
End hotel_pairs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
