From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1098 Require Export P1098_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1098.P1098_lib.
Module Export ProgramPredicates := P1098_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module expand_abbreviated_string.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (source: (@list Z)),
HoareFun ([i32; i32; i32;  * i32; i32;  * i32], i32)%ctype
  (fun '((_ as style), ((_ as repeats), ((_ as direction), ((_ as input), ((_ as length), (_ as output)))))) =>
  (“ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= 100) ”
  &&  “ ((@Forall Z) InputASCII ((@sublist Z) (0) (length) (source)) ) ”
  &&  (IntArray.full input 100 source )
  **  (IntArray.undef_seg output 0 19201 )))
  (fun '((_ as style), ((_ as repeats), ((_ as direction), ((_ as input), ((_ as length), (_ as output)))))) retval =>
  ((IntArray.full input 100 source )
  **  (IntArray.full output (retval + 1 ) ((@app Z) ((ExpansionPrefix (style) (repeats) (direction) (source) (length) (length))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg output (retval + 1 ) 19201 )))
  F.
End WithCEnv.
End expand_abbreviated_string.
Module append_expanded_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (prefix: (@list Z)),
HoareFun ([i32; i32; i32; i32; i32;  * i32; i32], i32)%ctype
  (fun '((_ as style), ((_ as repeats), ((_ as direction), ((_ as left), ((_ as right), ((_ as output), (_ as used))))))) =>
  (“ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (1 <= repeats) ”
  &&  “ (repeats <= 8) ”
  &&  “ (1 <= direction) ”
  &&  “ (direction <= 2) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ ((right - left ) <= 25) ”
  &&  “ (0 <= used) ”
  &&  “ ((used + 192 ) <= 19200) ”
  &&  (IntArray.full output used prefix )
  **  (IntArray.undef_seg output used 19201 )))
  (fun '((_ as style), ((_ as repeats), ((_ as direction), ((_ as left), ((_ as right), ((_ as output), (_ as used))))))) retval =>
  (“ (retval = (used + (((right - left ) - 1 ) * repeats ) )) ”
  &&  (IntArray.full output retval ((@app Z) (prefix) ((RangeFillPrefix (style) (repeats) (direction) (left) (right) (((right - left ) - 1 ))))) )
  **  (IntArray.undef_seg output retval 19201 )))
  F.
End WithCEnv.
End append_expanded_range.
Module render_range_character.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as style), (_ as code)) =>
  (“ (1 <= style) ”
  &&  “ (style <= 3) ”
  &&  “ (0 <= code) ”
  &&  “ (code <= 127) ”
  &&  emp))
  (fun '((_ as style), (_ as code)) retval =>
  (“ (retval = (RenderRangeCharacter (style) (code))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 127) ”
  &&  emp))
  F.
End WithCEnv.
End render_range_character.
Module is_expandable_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as left), (_ as right)) =>
  (TT && emp ))
  (fun '((_ as left), (_ as right)) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (RangeExpandable left right ) ”
  &&  “ (48 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= 122) ”
  &&  “ ((right - left ) <= 25) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ ~((RangeExpandable left right )) ”
  &&  emp)))
  F.
End WithCEnv.
End is_expandable_range.
End Specs.

Module FnPtrSpec.
Module expand_abbreviated_string.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "expand_abbreviated_string" ) ) Specs.expand_abbreviated_string.default.
End WithCEnv.
End expand_abbreviated_string.
Module append_expanded_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "append_expanded_range" ) ) Specs.append_expanded_range.default.
End WithCEnv.
End append_expanded_range.
Module render_range_character.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "render_range_character" ) ) Specs.render_range_character.default.
End WithCEnv.
End render_range_character.
Module is_expandable_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "is_expandable_range" ) ) Specs.is_expandable_range.default.
End WithCEnv.
End is_expandable_range.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
