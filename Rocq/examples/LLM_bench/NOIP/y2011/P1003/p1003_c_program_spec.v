From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1003 Require Export p1003_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1003.p1003_lib.
Module Export ProgramPredicates := p1003_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module top_carpet.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (left_values: (@list Z)),
ALL (bottom_values: (@list Z)),
ALL (width_values: (@list Z)),
ALL (height_values: (@list Z)),
HoareFun ([i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as count), ((_ as left), ((_ as bottom), ((_ as width), ((_ as height), ((_ as x), (_ as y))))))) =>
  (“ (0 <= count) ”
  &&  “ (count <= 10000) ”
  &&  “ (((@Zlength Z) (left_values)) = count) ”
  &&  “ (((@Zlength Z) (bottom_values)) = count) ”
  &&  “ (((@Zlength Z) (width_values)) = count) ”
  &&  “ (((@Zlength Z) (height_values)) = count) ”
  &&  “ (CoordinateList left_values ) ”
  &&  “ (CoordinateList bottom_values ) ”
  &&  “ (CoordinateList width_values ) ”
  &&  “ (CoordinateList height_values ) ”
  &&  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )))
  (fun '((_ as count), ((_ as left), ((_ as bottom), ((_ as width), ((_ as height), ((_ as x), (_ as y))))))) retval =>
  (“ (TopCarpet left_values bottom_values width_values height_values x y retval ) ”
  &&  (IntArray.full left count left_values )
  **  (IntArray.full bottom count bottom_values )
  **  (IntArray.full width count width_values )
  **  (IntArray.full height count height_values )))
  F.
End WithCEnv.
End top_carpet.
Module rectangle_covers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as left), ((_ as bottom), ((_ as width), ((_ as height), ((_ as x), (_ as y)))))) =>
  (“ (0 <= left) ”
  &&  “ (left <= 100000) ”
  &&  “ (0 <= bottom) ”
  &&  “ (bottom <= 100000) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 100000) ”
  &&  “ (0 <= height) ”
  &&  “ (height <= 100000) ”
  &&  emp))
  (fun '((_ as left), ((_ as bottom), ((_ as width), ((_ as height), ((_ as x), (_ as y)))))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (RectangleCovers left bottom width height x y ) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ ~((RectangleCovers left bottom width height x y )) ”
  &&  emp)))
  F.
End WithCEnv.
End rectangle_covers.
End Specs.

Module FnPtrSpec.
Module top_carpet.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "top_carpet" ) ) Specs.top_carpet.default.
End WithCEnv.
End top_carpet.
Module rectangle_covers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rectangle_covers" ) ) Specs.rectangle_covers.default.
End WithCEnv.
End rectangle_covers.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
