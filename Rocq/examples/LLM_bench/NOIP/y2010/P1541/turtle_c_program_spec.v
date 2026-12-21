From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1541 Require Export turtle_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1541.turtle_lib.
Module Export ProgramPredicates := turtle_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module turtle_chess.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (board_l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as board), ((_ as n), ((_ as c1), ((_ as c2), ((_ as c3), ((_ as c4), (_ as table))))))) =>
  (“ (TurtleInstance board_l n c1 c2 c3 c4 ) ”
  &&  (IntArray.full board n board_l )
  **  (IntArray.undef_full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) )))
  (fun '((_ as board), ((_ as n), ((_ as c1), ((_ as c2), ((_ as c3), ((_ as c4), (_ as table))))))) retval =>
  (EX (values: (@list Z)) ,
  “ (TurtleOptimal board_l c1 c2 c3 c4 retval ) ”
  &&  (IntArray.full board n board_l )
  **  (IntArray.full table ((c1 + 1 ) * ((c2 + 1 ) * ((c3 + 1 ) * (c4 + 1 ) ) ) ) values )))
  F.
End WithCEnv.
End turtle_chess.
Module turtle_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32; i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as table), ((_ as total), ((_ as index), ((_ as stride1), ((_ as stride2), ((_ as stride3), ((_ as a), ((_ as b), ((_ as c), ((_ as d), (_ as score))))))))))) =>
  (“ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (TurtleCellShape stride1 stride2 stride3 a b c d ) ”
  &&  “ (index = ((((a * stride1 ) + (b * stride2 ) ) + (c * stride3 ) ) + d )) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= 100) ”
  &&  “ (TurtlePredecessorsBounded values index stride1 stride2 stride3 a b c d ) ”
  &&  (IntArray.full table total values )))
  (fun '((_ as table), ((_ as total), ((_ as index), ((_ as stride1), ((_ as stride2), ((_ as stride3), ((_ as a), ((_ as b), ((_ as c), ((_ as d), (_ as score))))))))))) retval =>
  (EX (best: Z) ,
  “ (TurtlePredecessorMaximum values stride1 stride2 stride3 a b c d 4 best ) ”
  &&  “ (retval = (best + score )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= (100 * ((((a + b ) + c ) + d ) + 1 ) )) ”
  &&  (IntArray.full table total values )))
  F.
End WithCEnv.
End turtle_cell.
Module turtle_predecessor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as table), ((_ as total), ((_ as index), ((_ as stride), (_ as count))))) =>
  (“ (1 <= total) ”
  &&  “ (total <= 2825761) ”
  &&  “ (0 <= index) ”
  &&  “ (index < total) ”
  &&  “ (1 <= stride) ”
  &&  “ (stride <= 68921) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 40) ”
  &&  “ ((0 < count) -> ((0 <= (index - stride )) /\ ((index - stride ) < index))) ”
  &&  (IntArray.full table total values )))
  (fun '((_ as table), ((_ as total), ((_ as index), ((_ as stride), (_ as count))))) retval =>
  (“ ((0 < count) -> (retval = ((@Znth Z) ((index - stride )) (values) (0)))) ”
  &&  “ ((count = 0) -> (retval = 0)) ”
  &&  (IntArray.full table total values )))
  F.
End WithCEnv.
End turtle_predecessor.
Module count_cards.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (cards_l: (@list Z)),
HoareFun ([ * i32; i32;  * i32], void)%ctype
  (fun '((_ as cards), ((_ as m), (_ as counts))) =>
  (“ (1 <= m) ”
  &&  “ (m <= 120) ”
  &&  “ (CardsAdmissible cards_l m ) ”
  &&  (IntArray.full cards m cards_l )
  **  (IntArray.undef_full counts 4 )))
  (fun '((_ as cards), ((_ as m), (_ as counts))) (_ : unit) =>
  (EX (counts_l: (@list Z)) ,
  “ forall (k : Z), (((1 <= k) /\ (k <= 4)) -> (((@Znth Z) ((k - 1 )) (counts_l) (0)) = (CardFrequency (cards_l) (k)))) ”
  &&  (IntArray.full cards m cards_l )
  **  (IntArray.full counts 4 counts_l )))
  F.
End WithCEnv.
End count_cards.
End Specs.

Module FnPtrSpec.
Module turtle_chess.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "turtle_chess" ) ) Specs.turtle_chess.default.
End WithCEnv.
End turtle_chess.
Module turtle_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "turtle_cell" ) ) Specs.turtle_cell.default.
End WithCEnv.
End turtle_cell.
Module turtle_predecessor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "turtle_predecessor" ) ) Specs.turtle_predecessor.default.
End WithCEnv.
End turtle_predecessor.
Module count_cards.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_cards" ) ) Specs.count_cards.default.
End WithCEnv.
End count_cards.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
