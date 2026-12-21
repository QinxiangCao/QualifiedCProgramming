From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1053 Require Export p1053_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1053.p1053_lib.
Module Export ProgramPredicates := p1053_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module min_reseating_cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 2));  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
HoareFun ([i32;  * (CT_array (i32) (Some 2));  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as count), ((_ as neighbors), ((_ as seen), ((_ as clockwise), (_ as counterclockwise))))) =>
  (“ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.undef_full seen count )
  **  (IntArray.undef_full clockwise count )
  **  (IntArray.undef_full counterclockwise count )))
  (fun '((_ as count), ((_ as neighbors), ((_ as seen), ((_ as clockwise), (_ as counterclockwise))))) retval =>
  (EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count retval ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )))
  F.
End WithCEnv.
End min_reseating_cost.
End Specs.

Module FnPtrSpec.
Module min_reseating_cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "min_reseating_cost" ) ) Specs.min_reseating_cost.default.
End WithCEnv.
End min_reseating_cost.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
