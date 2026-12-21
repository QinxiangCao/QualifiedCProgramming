From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1074 Require Export p1074_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1074.p1074_lib.
Module Export ProgramPredicates := p1074_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve_target_sudoku.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 9))], i32)%ctype :=
  fun F =>
ALL (b: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 9))], i32)%ctype
  (fun board =>
  (“ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  (IntArray2.full board 9 9 b )))
  (fun board retval =>
  (“ (MaximumSudokuScore b retval ) ”
  &&  (IntArray2.full board 9 9 b )))
  F.
End WithCEnv.
End solve_target_sudoku.
Module search_best_sudoku_score.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 9))], i32)%ctype :=
  fun F =>
ALL (b: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 9))], i32)%ctype
  (fun board =>
  (“ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  (IntArray2.full board 9 9 b )))
  (fun board retval =>
  (“ (MaximumSudokuScore b retval ) ”
  &&  (IntArray2.full board 9 9 b )))
  F.
End WithCEnv.
End search_best_sudoku_score.
Module can_place_digit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 9)); i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (b: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 9)); i32; i32; i32], i32)%ctype
  (fun '((_ as board), ((_ as row), ((_ as col), (_ as digit)))) =>
  (“ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  (IntArray2.full board 9 9 b )))
  (fun '((_ as board), ((_ as row), ((_ as col), (_ as digit)))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b row col digit )) ”
  &&  (IntArray2.full board 9 9 b ))
  (“ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b row col digit ) ”
  &&  (IntArray2.full board 9 9 b ))))
  F.
End WithCEnv.
End can_place_digit.
End Specs.

Module FnPtrSpec.
Module solve_target_sudoku.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve_target_sudoku" ) ) Specs.solve_target_sudoku.default.
End WithCEnv.
End solve_target_sudoku.
Module search_best_sudoku_score.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "search_best_sudoku_score" ) ) Specs.search_best_sudoku_score.default.
End WithCEnv.
End search_best_sudoku_score.
Module can_place_digit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "can_place_digit" ) ) Specs.can_place_digit.default.
End WithCEnv.
End can_place_digit.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
