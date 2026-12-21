From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1074 Require Import p1074_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1074 Require Import p1074_c_program_spec.
Import p1074_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1074.p1074_lib.
Local Open Scope sac_scope.

(*----- Function can_place_digit -----*)

Definition can_place_digit_safety_wit_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "scan_index" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_digit_safety_wit_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_column" ) )) # Int  |->_)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_digit_safety_wit_3 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_top" ) )) # Int  |->_)
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (((row ÷ 3 ) * 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((row ÷ 3 ) * 3 )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_top" ) )) # Int  |->_)
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (((row ÷ 3 ) * 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((row ÷ 3 ) * 3 )) ”
).

Definition can_place_digit_safety_wit_3_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_top" ) )) # Int  |->_)
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (((row ÷ 3 ) * 3 ) <= INT_MAX) ”
.

Definition can_place_digit_safety_wit_3_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_top" ) )) # Int  |->_)
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((INT_MIN) <= ((row ÷ 3 ) * 3 )) ”
.

Definition can_place_digit_safety_wit_4 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_top" ) )) # Int  |->_)
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((row <> (INT_MIN)) \/ (3 <> (-1))) ”
  &&  “ (3 <> 0) ”
.

Definition can_place_digit_safety_wit_5 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_top" ) )) # Int  |->_)
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition can_place_digit_safety_wit_6 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_top" ) )) # Int  |->_)
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition can_place_digit_safety_wit_7 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_left" ) )) # Int  |->_)
  **  ((( &( "box_top" ) )) # Int  |-> ((row ÷ 3 ) * 3 ))
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (((col ÷ 3 ) * 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((col ÷ 3 ) * 3 )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_left" ) )) # Int  |->_)
  **  ((( &( "box_top" ) )) # Int  |-> ((row ÷ 3 ) * 3 ))
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (((col ÷ 3 ) * 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((col ÷ 3 ) * 3 )) ”
).

Definition can_place_digit_safety_wit_7_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_left" ) )) # Int  |->_)
  **  ((( &( "box_top" ) )) # Int  |-> ((row ÷ 3 ) * 3 ))
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (((col ÷ 3 ) * 3 ) <= INT_MAX) ”
.

Definition can_place_digit_safety_wit_7_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_left" ) )) # Int  |->_)
  **  ((( &( "box_top" ) )) # Int  |-> ((row ÷ 3 ) * 3 ))
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((INT_MIN) <= ((col ÷ 3 ) * 3 )) ”
.

Definition can_place_digit_safety_wit_8 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_left" ) )) # Int  |->_)
  **  ((( &( "box_top" ) )) # Int  |-> ((row ÷ 3 ) * 3 ))
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((col <> (INT_MIN)) \/ (3 <> (-1))) ”
  &&  “ (3 <> 0) ”
.

Definition can_place_digit_safety_wit_9 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_left" ) )) # Int  |->_)
  **  ((( &( "box_top" ) )) # Int  |-> ((row ÷ 3 ) * 3 ))
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition can_place_digit_safety_wit_10 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "box_left" ) )) # Int  |->_)
  **  ((( &( "box_top" ) )) # Int  |-> ((row ÷ 3 ) * 3 ))
  **  ((( &( "box_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_index" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  (IntArray2.full board 9 9 b )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition can_place_digit_safety_wit_11 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH2 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH3 : (0 <= box_top)) (PreH4 : (box_top <= 6)) (PreH5 : (0 <= box_left)) (PreH6 : (box_left <= 6)) (PreH7 : (SudokuBoardWithDigitsOrBlanks b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : (1 <= digit)) (PreH13 : (digit <= 9)) (PreH14 : (0 <= scan_index)) (PreH15 : (scan_index <= 9)) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition can_place_digit_safety_wit_12 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) = digit)) (PreH2 : (scan_index < 9)) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (0 <= scan_index)) (PreH17 : (scan_index <= 9)) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_digit_safety_wit_13 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_digit_safety_wit_14 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
|--
  “ ((scan_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_index + 1 )) ”
.

Definition can_place_digit_safety_wit_15 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_digit_safety_wit_16 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH2 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH3 : (0 <= box_top)) (PreH4 : (box_top <= 6)) (PreH5 : (0 <= box_left)) (PreH6 : (box_left <= 6)) (PreH7 : (SudokuBoardWithDigitsOrBlanks b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : (1 <= digit)) (PreH13 : (digit <= 9)) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH15 : (box_top <= scan_index)) (PreH16 : (scan_index <= (box_top + 3 ))) (PreH17 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((box_top + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (box_top + 3 )) ”
.

Definition can_place_digit_safety_wit_17 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH2 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH3 : (0 <= box_top)) (PreH4 : (box_top <= 6)) (PreH5 : (0 <= box_left)) (PreH6 : (box_left <= 6)) (PreH7 : (SudokuBoardWithDigitsOrBlanks b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : (1 <= digit)) (PreH13 : (digit <= 9)) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH15 : (box_top <= scan_index)) (PreH16 : (scan_index <= (box_top + 3 ))) (PreH17 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition can_place_digit_safety_wit_18 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH2 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH3 : (0 <= box_top)) (PreH4 : (box_top <= 6)) (PreH5 : (0 <= box_left)) (PreH6 : (box_left <= 6)) (PreH7 : (SudokuBoardWithDigitsOrBlanks b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : (1 <= digit)) (PreH13 : (digit <= 9)) (PreH14 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH15 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH17 : (box_top <= scan_index)) (PreH18 : (scan_index < (box_top + 3 ))) (PreH19 : (0 <= scan_index)) (PreH20 : (scan_index < 9)) (PreH21 : (0 <= box_column)) (PreH22 : (box_column <= 9)) (PreH23 : (box_left <= box_column)) (PreH24 : (box_column <= (box_left + 3 ))) (PreH25 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH26 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((box_left + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (box_left + 3 )) ”
.

Definition can_place_digit_safety_wit_19 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH2 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH3 : (0 <= box_top)) (PreH4 : (box_top <= 6)) (PreH5 : (0 <= box_left)) (PreH6 : (box_left <= 6)) (PreH7 : (SudokuBoardWithDigitsOrBlanks b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : (1 <= digit)) (PreH13 : (digit <= 9)) (PreH14 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH15 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH17 : (box_top <= scan_index)) (PreH18 : (scan_index < (box_top + 3 ))) (PreH19 : (0 <= scan_index)) (PreH20 : (scan_index < 9)) (PreH21 : (0 <= box_column)) (PreH22 : (box_column <= 9)) (PreH23 : (box_left <= box_column)) (PreH24 : (box_column <= (box_left + 3 ))) (PreH25 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH26 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition can_place_digit_safety_wit_20 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_digit_safety_wit_21 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
|--
  “ ((box_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (box_column + 1 )) ”
.

Definition can_place_digit_safety_wit_22 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_digit_safety_wit_23 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_column >= (box_left + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH16 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH18 : (box_top <= scan_index)) (PreH19 : (scan_index < (box_top + 3 ))) (PreH20 : (0 <= scan_index)) (PreH21 : (scan_index < 9)) (PreH22 : (0 <= box_column)) (PreH23 : (box_column <= 9)) (PreH24 : (box_left <= box_column)) (PreH25 : (box_column <= (box_left + 3 ))) (PreH26 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH27 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((scan_index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_index + 1 )) ”
.

Definition can_place_digit_safety_wit_24 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_column >= (box_left + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH16 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH18 : (box_top <= scan_index)) (PreH19 : (scan_index < (box_top + 3 ))) (PreH20 : (0 <= scan_index)) (PreH21 : (scan_index < 9)) (PreH22 : (0 <= box_column)) (PreH23 : (box_column <= 9)) (PreH24 : (box_left <= box_column)) (PreH25 : (box_column <= (box_left + 3 ))) (PreH26 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH27 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_digit_safety_wit_25 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (scan_index >= (box_top + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH16 : (box_top <= scan_index)) (PreH17 : (scan_index <= (box_top + 3 ))) (PreH18 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ((( &( "box_top" ) )) # Int  |-> box_top)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "box_left" ) )) # Int  |-> box_left)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "box_column" ) )) # Int  |-> box_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "digit" ) )) # Int  |-> digit)
  **  ((( &( "scan_index" ) )) # Int  |-> scan_index)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_digit_entail_wit_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  (IntArray2.full board 9 9 b )
|--
  “ (((row ÷ 3 ) * 3 ) = ((row ÷ 3 ) * 3 )) ”
  &&  “ (((col ÷ 3 ) * 3 ) = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= ((row ÷ 3 ) * 3 )) ”
  &&  “ (((row ÷ 3 ) * 3 ) <= 6) ”
  &&  “ (0 <= ((col ÷ 3 ) * 3 )) ”
  &&  “ (((col ÷ 3 ) * 3 ) <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (((col ÷ 3 ) * 3 ) <= 6) ”
  &&  “ (0 <= ((col ÷ 3 ) * 3 )) ”
  &&  “ (((row ÷ 3 ) * 3 ) <= 6) ”
  &&  “ (0 <= ((row ÷ 3 ) * 3 )) ”
  &&  emp
).

Definition can_place_digit_entail_wit_1_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))
.

Definition can_place_digit_entail_wit_1_split_goal_2 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  (SudokuBoardWithDigitsOrBlanks b )
.

Definition can_place_digit_entail_wit_1_split_goal_3 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  (((col ÷ 3 ) * 3 ) <= 6)
.

Definition can_place_digit_entail_wit_1_split_goal_4 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  (0 <= ((col ÷ 3 ) * 3 ))
.

Definition can_place_digit_entail_wit_1_split_goal_5 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  (((row ÷ 3 ) * 3 ) <= 6)
.

Definition can_place_digit_entail_wit_1_split_goal_6 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : (1 <= digit)) (PreH8 : (digit <= 9)),
  (0 <= ((row ÷ 3 ) * 3 ))
.

Definition can_place_digit_entail_wit_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= (scan_index + 1 )) ”
  &&  “ ((scan_index + 1 ) <= 9) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (scan_index + 1 ))) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (scan_index + 1 ))) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  emp
).

Definition can_place_digit_entail_wit_2_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  forall (t : Z), (((0 <= t) /\ (t < (scan_index + 1 ))) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))
.

Definition can_place_digit_entail_wit_3 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index >= 9)) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (0 <= scan_index)) (PreH16 : (scan_index <= 9)) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  “ (box_top <= box_top) ”
  &&  “ (box_top <= (box_top + 3 )) ”
  &&  “ forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < box_top)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit)) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index >= 9)) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (0 <= scan_index)) (PreH16 : (scan_index <= 9)) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  TT && emp 
|--
  “ forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < box_top)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  emp
).

Definition can_place_digit_entail_wit_3_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index >= 9)) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (0 <= scan_index)) (PreH16 : (scan_index <= 9)) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < box_top)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))
.

Definition can_place_digit_entail_wit_3_split_goal_2 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index >= 9)) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (0 <= scan_index)) (PreH16 : (scan_index <= 9)) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))
.

Definition can_place_digit_entail_wit_4 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index < (box_top + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH16 : (box_top <= scan_index)) (PreH17 : (scan_index <= (box_top + 3 ))) (PreH18 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
|--
  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  “ (box_top <= scan_index) ”
  &&  “ (scan_index < (box_top + 3 )) ”
  &&  “ (0 <= scan_index) ”
  &&  “ (scan_index < 9) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 9) ”
  &&  “ (box_left <= box_left) ”
  &&  “ (box_left <= (box_left + 3 )) ”
  &&  “ forall (t : Z), (((box_left <= t) /\ (t < box_left)) -> ((board_cell (b) (scan_index) (t)) <> digit)) ”
  &&  “ forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit)) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index < (box_top + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH16 : (box_top <= scan_index)) (PreH17 : (scan_index <= (box_top + 3 ))) (PreH18 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  TT && emp 
|--
  “ forall (t : Z), (((box_left <= t) /\ (t < box_left)) -> ((board_cell (b) (scan_index) (t)) <> digit)) ”
  &&  emp
).

Definition can_place_digit_entail_wit_4_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index < (box_top + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH16 : (box_top <= scan_index)) (PreH17 : (scan_index <= (box_top + 3 ))) (PreH18 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  forall (t : Z), (((box_left <= t) /\ (t < box_left)) -> ((board_cell (b) (scan_index) (t)) <> digit))
.

Definition can_place_digit_entail_wit_5 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
|--
  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  “ (box_top <= scan_index) ”
  &&  “ (scan_index < (box_top + 3 )) ”
  &&  “ (0 <= scan_index) ”
  &&  “ (scan_index < 9) ”
  &&  “ (0 <= (box_column + 1 )) ”
  &&  “ ((box_column + 1 ) <= 9) ”
  &&  “ (box_left <= (box_column + 1 )) ”
  &&  “ ((box_column + 1 ) <= (box_left + 3 )) ”
  &&  “ forall (t : Z), (((box_left <= t) /\ (t < (box_column + 1 ))) -> ((board_cell (b) (scan_index) (t)) <> digit)) ”
  &&  “ forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit)) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  TT && emp 
|--
  “ forall (t : Z), (((box_left <= t) /\ (t < (box_column + 1 ))) -> ((board_cell (b) (scan_index) (t)) <> digit)) ”
  &&  emp
).

Definition can_place_digit_entail_wit_5_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) <> digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  forall (t : Z), (((box_left <= t) /\ (t < (box_column + 1 ))) -> ((board_cell (b) (scan_index) (t)) <> digit))
.

Definition can_place_digit_entail_wit_6 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_column >= (box_left + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH16 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH18 : (box_top <= scan_index)) (PreH19 : (scan_index < (box_top + 3 ))) (PreH20 : (0 <= scan_index)) (PreH21 : (scan_index < 9)) (PreH22 : (0 <= box_column)) (PreH23 : (box_column <= 9)) (PreH24 : (box_left <= box_column)) (PreH25 : (box_column <= (box_left + 3 ))) (PreH26 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH27 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
|--
  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  “ (box_top <= (scan_index + 1 )) ”
  &&  “ ((scan_index + 1 ) <= (box_top + 3 )) ”
  &&  “ forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < (scan_index + 1 ))) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit)) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_column >= (box_left + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH16 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH18 : (box_top <= scan_index)) (PreH19 : (scan_index < (box_top + 3 ))) (PreH20 : (0 <= scan_index)) (PreH21 : (scan_index < 9)) (PreH22 : (0 <= box_column)) (PreH23 : (box_column <= 9)) (PreH24 : (box_left <= box_column)) (PreH25 : (box_column <= (box_left + 3 ))) (PreH26 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH27 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  TT && emp 
|--
  “ forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < (scan_index + 1 ))) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit)) ”
  &&  emp
).

Definition can_place_digit_entail_wit_6_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  (PreH1 : (box_column >= (box_left + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH16 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH18 : (box_top <= scan_index)) (PreH19 : (scan_index < (box_top + 3 ))) (PreH20 : (0 <= scan_index)) (PreH21 : (scan_index < 9)) (PreH22 : (0 <= box_column)) (PreH23 : (box_column <= 9)) (PreH24 : (box_left <= box_column)) (PreH25 : (box_column <= (box_left + 3 ))) (PreH26 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH27 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < (scan_index + 1 ))) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))
.

Definition can_place_digit_return_wit_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index >= (box_top + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH16 : (box_top <= scan_index)) (PreH17 : (scan_index <= (box_top + 3 ))) (PreH18 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
|--
  “ (1 = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b row col digit ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index >= (box_top + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH16 : (box_top <= scan_index)) (PreH17 : (scan_index <= (box_top + 3 ))) (PreH18 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  TT && emp 
|--
  “ (DigitAbsentFromRowColumnAndBox b row col digit ) ”
  &&  emp
).

Definition can_place_digit_return_wit_1_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  (PreH1 : (scan_index >= (box_top + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH16 : (box_top <= scan_index)) (PreH17 : (scan_index <= (box_top + 3 ))) (PreH18 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (DigitAbsentFromRowColumnAndBox b row col digit )
.

Definition can_place_digit_return_wit_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
|--
  “ (0 = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b row col digit )) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  TT && emp 
|--
  “ ~((DigitAbsentFromRowColumnAndBox b row col digit )) ”
  &&  emp
).

Definition can_place_digit_return_wit_2_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (box_column < (box_left + 3 ))) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH17 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH19 : (box_top <= scan_index)) (PreH20 : (scan_index < (box_top + 3 ))) (PreH21 : (0 <= scan_index)) (PreH22 : (scan_index < 9)) (PreH23 : (0 <= box_column)) (PreH24 : (box_column <= 9)) (PreH25 : (box_left <= box_column)) (PreH26 : (box_column <= (box_left + 3 ))) (PreH27 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH28 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  ~((DigitAbsentFromRowColumnAndBox b row col digit ))
.

Definition can_place_digit_return_wit_3 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) = digit)) (PreH2 : (scan_index < 9)) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (0 <= scan_index)) (PreH17 : (scan_index <= 9)) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (0 = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b row col digit )) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) = digit)) (PreH2 : (scan_index < 9)) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (0 <= scan_index)) (PreH17 : (scan_index <= 9)) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  TT && emp 
|--
  “ ~((DigitAbsentFromRowColumnAndBox b row col digit )) ”
  &&  emp
).

Definition can_place_digit_return_wit_3_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) = digit)) (PreH2 : (scan_index < 9)) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (0 <= scan_index)) (PreH17 : (scan_index <= 9)) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  ~((DigitAbsentFromRowColumnAndBox b row col digit ))
.

Definition can_place_digit_return_wit_4 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (0 = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b row col digit )) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  TT && emp 
|--
  “ ~((DigitAbsentFromRowColumnAndBox b row col digit )) ”
  &&  emp
).

Definition can_place_digit_return_wit_4_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)) = digit)) (PreH2 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH3 : (scan_index < 9)) (PreH4 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH5 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH6 : (0 <= box_top)) (PreH7 : (box_top <= 6)) (PreH8 : (0 <= box_left)) (PreH9 : (box_left <= 6)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row < 9)) (PreH13 : (0 <= col)) (PreH14 : (col < 9)) (PreH15 : (1 <= digit)) (PreH16 : (digit <= 9)) (PreH17 : (0 <= scan_index)) (PreH18 : (scan_index <= 9)) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  ~((DigitAbsentFromRowColumnAndBox b row col digit ))
.

Definition can_place_digit_partial_solve_wit_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (scan_index < 9)) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (0 <= scan_index)) (PreH16 : (scan_index <= 9)) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (scan_index < 9) ”
  &&  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= scan_index) ”
  &&  “ (scan_index <= 9) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  ((((board + (row * (9 * sizeof(INT)))) + (scan_index * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (row * (9 * sizeof(INT)))) scan_index 0 9 (Znth row b inhabitant) )
  **  (IntArray2.missing_i board row 0 9 9 b )
.

Definition can_place_digit_partial_solve_wit_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit)) (PreH2 : (scan_index < 9)) (PreH3 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH4 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH5 : (0 <= box_top)) (PreH6 : (box_top <= 6)) (PreH7 : (0 <= box_left)) (PreH8 : (box_left <= 6)) (PreH9 : (SudokuBoardWithDigitsOrBlanks b )) (PreH10 : (0 <= row)) (PreH11 : (row < 9)) (PreH12 : (0 <= col)) (PreH13 : (col < 9)) (PreH14 : (1 <= digit)) (PreH15 : (digit <= 9)) (PreH16 : (0 <= scan_index)) (PreH17 : (scan_index <= 9)) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (((@Znth Z) (scan_index) ((Znth row b inhabitant)) (0)) <> digit) ”
  &&  “ (scan_index < 9) ”
  &&  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (0 <= scan_index) ”
  &&  “ (scan_index <= 9) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < scan_index)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  ((((board + (scan_index * (9 * sizeof(INT)))) + (col * sizeof(INT)))) # Int  |-> ((@Znth Z) (col) ((Znth scan_index b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_index * (9 * sizeof(INT)))) col 0 9 (Znth scan_index b inhabitant) )
  **  (IntArray2.missing_i board scan_index 0 9 9 b )
.

Definition can_place_digit_partial_solve_wit_3 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (digit: Z) (box_top: Z) (box_left: Z) (box_column: Z) (scan_index: Z)  `(Inhabited (@list Z)) (PreH1 : (box_column < (box_left + 3 ))) (PreH2 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH3 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH4 : (0 <= box_top)) (PreH5 : (box_top <= 6)) (PreH6 : (0 <= box_left)) (PreH7 : (box_left <= 6)) (PreH8 : (SudokuBoardWithDigitsOrBlanks b )) (PreH9 : (0 <= row)) (PreH10 : (row < 9)) (PreH11 : (0 <= col)) (PreH12 : (col < 9)) (PreH13 : (1 <= digit)) (PreH14 : (digit <= 9)) (PreH15 : (box_top = ((row ÷ 3 ) * 3 ))) (PreH16 : (box_left = ((col ÷ 3 ) * 3 ))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit)))) (PreH18 : (box_top <= scan_index)) (PreH19 : (scan_index < (box_top + 3 ))) (PreH20 : (0 <= scan_index)) (PreH21 : (scan_index < 9)) (PreH22 : (0 <= box_column)) (PreH23 : (box_column <= 9)) (PreH24 : (box_left <= box_column)) (PreH25 : (box_column <= (box_left + 3 ))) (PreH26 : forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit))) (PreH27 : forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit))),
  (IntArray2.full board 9 9 b )
|--
  “ (box_column < (box_left + 3 )) ”
  &&  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ (0 <= box_top) ”
  &&  “ (box_top <= 6) ”
  &&  “ (0 <= box_left) ”
  &&  “ (box_left <= 6) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ (box_top = ((row ÷ 3 ) * 3 )) ”
  &&  “ (box_left = ((col ÷ 3 ) * 3 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 9)) -> (((board_cell (b) (row) (t)) <> digit) /\ ((board_cell (b) (t) (col)) <> digit))) ”
  &&  “ (box_top <= scan_index) ”
  &&  “ (scan_index < (box_top + 3 )) ”
  &&  “ (0 <= scan_index) ”
  &&  “ (scan_index < 9) ”
  &&  “ (0 <= box_column) ”
  &&  “ (box_column <= 9) ”
  &&  “ (box_left <= box_column) ”
  &&  “ (box_column <= (box_left + 3 )) ”
  &&  “ forall (t : Z), (((box_left <= t) /\ (t < box_column)) -> ((board_cell (b) (scan_index) (t)) <> digit)) ”
  &&  “ forall (s : Z), forall (t : Z), (((((box_top <= s) /\ (s < scan_index)) /\ (box_left <= t)) /\ (t < (box_left + 3 ))) -> ((board_cell (b) (s) (t)) <> digit)) ”
  &&  ((((board + (scan_index * (9 * sizeof(INT)))) + (box_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (box_column) ((Znth scan_index b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_index * (9 * sizeof(INT)))) box_column 0 9 (Znth scan_index b inhabitant) )
  **  (IntArray2.missing_i board scan_index 0 9 9 b )
.

(*----- Function search_best_sudoku_score -----*)

Definition search_best_sudoku_score_safety_wit_1 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "row" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition search_best_sudoku_score_safety_wit_2 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "row" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_3 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "col" ) )) # Int  |->_)
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition search_best_sudoku_score_safety_wit_4 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "col" ) )) # Int  |->_)
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_5 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "fewest_candidates" ) )) # Int  |->_)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition search_best_sudoku_score_safety_wit_6 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "scan_row" ) )) # Int  |->_)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_7 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "scan_column" ) )) # Int  |->_)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_8 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "candidate_digit" ) )) # Int  |->_)
  **  ((( &( "scan_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_9 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "candidate_count" ) )) # Int  |->_)
  **  ((( &( "candidate_digit" ) )) # Int  |-> 0)
  **  ((( &( "scan_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_10 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "best_score" ) )) # Int  |->_)
  **  ((( &( "candidate_count" ) )) # Int  |-> 0)
  **  ((( &( "candidate_digit" ) )) # Int  |-> 0)
  **  ((( &( "scan_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition search_best_sudoku_score_safety_wit_11 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "best_score" ) )) # Int  |->_)
  **  ((( &( "candidate_count" ) )) # Int  |-> 0)
  **  ((( &( "candidate_digit" ) )) # Int  |-> 0)
  **  ((( &( "scan_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_12 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "completion_score" ) )) # Int  |->_)
  **  ((( &( "best_score" ) )) # Int  |-> (-1))
  **  ((( &( "candidate_count" ) )) # Int  |-> 0)
  **  ((( &( "candidate_digit" ) )) # Int  |-> 0)
  **  ((( &( "scan_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_13 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "total_score" ) )) # Int  |->_)
  **  ((( &( "completion_score" ) )) # Int  |-> 0)
  **  ((( &( "best_score" ) )) # Int  |-> (-1))
  **  ((( &( "candidate_count" ) )) # Int  |-> 0)
  **  ((( &( "candidate_digit" ) )) # Int  |-> 0)
  **  ((( &( "scan_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_14 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  ((( &( "edge_distance" ) )) # Int  |->_)
  **  ((( &( "total_score" ) )) # Int  |-> 0)
  **  ((( &( "completion_score" ) )) # Int  |-> 0)
  **  ((( &( "best_score" ) )) # Int  |-> (-1))
  **  ((( &( "candidate_count" ) )) # Int  |-> 0)
  **  ((( &( "candidate_digit" ) )) # Int  |-> 0)
  **  ((( &( "scan_column" ) )) # Int  |-> 0)
  **  ((( &( "scan_row" ) )) # Int  |-> 0)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> 10)
  **  ((( &( "col" ) )) # Int  |-> (-1))
  **  ((( &( "row" ) )) # Int  |-> (-1))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_15 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (best_score = (-1))) (PreH2 : (total_score = 0)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (NonzeroDigitsRespectSudokuRules b )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row <= 9)) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition search_best_sudoku_score_safety_wit_16 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_row < 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row <= 9)) (PreH8 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_17 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (best_score = (-1))) (PreH2 : (total_score = 0)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (NonzeroDigitsRespectSudokuRules b )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition search_best_sudoku_score_safety_wit_18 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_column < 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_19 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) = 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_20 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) = 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> 0)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_21 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (best_score = (-1))) (PreH2 : (total_score = 0)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (NonzeroDigitsRespectSudokuRules b )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column < 9)) (PreH9 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition search_best_sudoku_score_safety_wit_22 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ False ”
.

Definition search_best_sudoku_score_safety_wit_23 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ False ”
.

Definition search_best_sudoku_score_safety_wit_24 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (candidate_count + 1 )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (candidate_count + 1 )) ”
).

Definition search_best_sudoku_score_safety_wit_24_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_count + 1 ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_24_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (candidate_count + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_25 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_26 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> (candidate_count + 1 ))
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_digit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (candidate_digit + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_27 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> (candidate_count + 1 ))
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_28 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_digit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (candidate_digit + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_29 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_30 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (candidate_count < fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> scan_row)
  **  ((( &( "col" ) )) # Int  |-> scan_column)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> candidate_count)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_31 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (candidate_count < fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> scan_row)
  **  ((( &( "col" ) )) # Int  |-> scan_column)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> candidate_count)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_32 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (candidate_count >= fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_33 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (candidate_count >= fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_34 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) <> 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_35 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) <> 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_36 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((scan_row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_row + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_37 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_38 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_row >= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row <= 9)) (PreH8 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition search_best_sudoku_score_safety_wit_39 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_row >= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row <= 9)) (PreH8 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_40 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (row = (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_41 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (SudokuBoardWithDigitsOrBlanks b )) (PreH2 : (NonzeroDigitsRespectSudokuRules b )) (PreH3 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH4 : (0 <= scan_row)) (PreH5 : (scan_row <= 9)) (PreH6 : (total_score = (score_of_scanned_cells (b) (scan_row) (0)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition search_best_sudoku_score_safety_wit_42 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_row < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row <= 9)) (PreH7 : (total_score = (score_of_scanned_cells (b) (scan_row) (0)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_43 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (SudokuBoardWithDigitsOrBlanks b )) (PreH2 : (NonzeroDigitsRespectSudokuRules b )) (PreH3 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH4 : (0 <= scan_row)) (PreH5 : (scan_row < 9)) (PreH6 : (0 <= scan_column)) (PreH7 : (scan_column <= 9)) (PreH8 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition search_best_sudoku_score_safety_wit_44 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_row ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_row )) ”
.

Definition search_best_sudoku_score_safety_wit_45 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_46 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_row ) < scan_row)) (PreH2 : (scan_column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (NonzeroDigitsRespectSudokuRules b )) (PreH5 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_row ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_row )) ”
.

Definition search_best_sudoku_score_safety_wit_47 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_row ) < scan_row)) (PreH2 : (scan_column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (NonzeroDigitsRespectSudokuRules b )) (PreH5 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_48 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column >= scan_row)) (PreH2 : ((8 - scan_row ) >= scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_49 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column >= (8 - scan_row ))) (PreH2 : ((8 - scan_row ) < scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_50 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column < scan_row)) (PreH2 : ((8 - scan_row ) >= scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_51 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column < (8 - scan_row ))) (PreH2 : ((8 - scan_row ) < scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_52 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column < (8 - scan_row ))) (PreH2 : ((8 - scan_row ) < scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_53 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column < scan_row)) (PreH2 : ((8 - scan_row ) >= scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_54 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column >= (8 - scan_row ))) (PreH2 : ((8 - scan_row ) < scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_55 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : (scan_column >= scan_row)) (PreH2 : ((8 - scan_row ) >= scan_row)) (PreH3 : (scan_column < 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_56 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ False ”
.

Definition search_best_sudoku_score_safety_wit_57 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ False ”
.

Definition search_best_sudoku_score_safety_wit_58 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_59 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_60 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 - scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_61 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition search_best_sudoku_score_safety_wit_62 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_62_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_62_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_63 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_63_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_63_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_64 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((6 + (8 - scan_column ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 + (8 - scan_column ) )) ”
.

Definition search_best_sudoku_score_safety_wit_65 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition search_best_sudoku_score_safety_wit_66 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_66_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_66_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_67 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_67_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_67_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_68 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((6 + (8 - scan_column ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 + (8 - scan_column ) )) ”
.

Definition search_best_sudoku_score_safety_wit_69 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition search_best_sudoku_score_safety_wit_70 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_70_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_70_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_71 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) )) ”
).

Definition search_best_sudoku_score_safety_wit_71_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_71_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) )) ”
.

Definition search_best_sudoku_score_safety_wit_72 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((6 + scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 + scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_73 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition search_best_sudoku_score_safety_wit_74 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_74_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_74_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_75 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) )) ”
).

Definition search_best_sudoku_score_safety_wit_75_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_75_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) )) ”
.

Definition search_best_sudoku_score_safety_wit_76 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((6 + scan_column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 + scan_column )) ”
.

Definition search_best_sudoku_score_safety_wit_77 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition search_best_sudoku_score_safety_wit_78 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_78_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_78_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_79 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_79_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_79_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_80 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((6 + (8 - scan_row ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 + (8 - scan_row ) )) ”
.

Definition search_best_sudoku_score_safety_wit_81 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition search_best_sudoku_score_safety_wit_82 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) )) ”
).

Definition search_best_sudoku_score_safety_wit_82_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_82_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) )) ”
.

Definition search_best_sudoku_score_safety_wit_83 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) )) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) )) ”
).

Definition search_best_sudoku_score_safety_wit_83_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) <= INT_MAX) ”
.

Definition search_best_sudoku_score_safety_wit_83_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((INT_MIN) <= (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) )) ”
.

Definition search_best_sudoku_score_safety_wit_84 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((6 + scan_row ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 + scan_row )) ”
.

Definition search_best_sudoku_score_safety_wit_85 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition search_best_sudoku_score_safety_wit_86 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_87 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_88 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_89 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_column ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_90 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_91 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_92 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_93 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_column)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_94 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_95 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> (8 - scan_row ))
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_96 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((scan_column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_column + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_97 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> (total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ))
  **  ((( &( "edge_distance" ) )) # Int  |-> scan_row)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_98 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((scan_row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan_row + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_99 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_100 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_101 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (SudokuBoardWithDigitsOrBlanks b )) (PreH2 : (NonzeroDigitsRespectSudokuRules b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= col)) (PreH6 : (col < 9)) (PreH7 : ((board_cell (b) (row) (col)) = 0)) (PreH8 : (1 <= candidate_digit)) (PreH9 : (candidate_digit <= 10)) (PreH10 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition search_best_sudoku_score_safety_wit_102 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ False ”
.

Definition search_best_sudoku_score_safety_wit_103 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ False ”
.

Definition search_best_sudoku_score_safety_wit_104 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH4 : (candidate_digit <= 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= col)) (PreH10 : (col < 9)) (PreH11 : ((board_cell (b) (row) (col)) = 0)) (PreH12 : (1 <= candidate_digit)) (PreH13 : (candidate_digit <= 10)) (PreH14 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH15 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> retval_2)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition search_best_sudoku_score_safety_wit_105 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 > best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> retval_2)
  **  ((( &( "completion_score" ) )) # Int  |-> retval_2)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_digit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (candidate_digit + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_106 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 > best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> retval_2)
  **  ((( &( "completion_score" ) )) # Int  |-> retval_2)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_107 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 <= best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> retval_2)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_digit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (candidate_digit + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_108 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 <= best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> retval_2)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_safety_wit_109 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ ((candidate_digit + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (candidate_digit + 1 )) ”
.

Definition search_best_sudoku_score_safety_wit_110 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  (IntArray2.full board 9 9 b )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition search_best_sudoku_score_entail_wit_1 :=
(
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  (IntArray2.full board 9 9 b )
|--
  “ ((-1) = (-1)) ”
  &&  “ (0 = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 0 0 (-1) (-1) 10 ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z)))  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  TT && emp 
|--
  “ (BlankWithFewestLegalDigitsInPrefix b 0 0 (-1) (-1) 10 ) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_1_split_goal_1 :=
forall (b: (@list (@list Z)))  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  (BlankWithFewestLegalDigitsInPrefix b 0 0 (-1) (-1) 10 )
.

Definition search_best_sudoku_score_entail_wit_1_split_goal_2 :=
forall (b: (@list (@list Z)))  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))) (PreH3 : (NonzeroDigitsRespectSudokuRules b )),
  (SudokuBoardWithDigitsOrBlanks b )
.

Definition search_best_sudoku_score_entail_wit_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (scan_row < 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row <= 9)) (PreH8 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates ) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_3 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) = 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 10) ”
  &&  “ (0 = (count_legal_digits_below (b) (scan_row) (scan_column) (1))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) = 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  TT && emp 
|--
  “ (0 = (count_legal_digits_below (b) (scan_row) (scan_column) (1))) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_3_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) = 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (0 = (count_legal_digits_below (b) (scan_row) (scan_column) (1)))
.

Definition search_best_sudoku_score_entail_wit_3_split_goal_2 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) = 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  ((board_cell (b) (scan_row) (scan_column)) = 0)
.

Definition search_best_sudoku_score_entail_wit_4_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit))) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_4_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit))) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_5_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit))) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_5_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit))) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_6_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= (candidate_digit + 1 )) ”
  &&  “ ((candidate_digit + 1 ) <= 10) ”
  &&  “ ((candidate_count + 1 ) = (count_legal_digits_below (b) (scan_row) (scan_column) ((candidate_digit + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  TT && emp 
|--
  “ ((candidate_count + 1 ) = (count_legal_digits_below (b) (scan_row) (scan_column) ((candidate_digit + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_6_1_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval <> 0)),
  ((candidate_count + 1 ) = (count_legal_digits_below (b) (scan_row) (scan_column) ((candidate_digit + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_6_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= (candidate_digit + 1 )) ”
  &&  “ ((candidate_digit + 1 ) <= 10) ”
  &&  “ (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) ((candidate_digit + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  TT && emp 
|--
  “ (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) ((candidate_digit + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_6_2_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b scan_row scan_column candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (best_score = (-1))) (PreH5 : (total_score = 0)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column < 9)) (PreH12 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH13 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH14 : (1 <= candidate_digit)) (PreH15 : (candidate_digit <= 10)) (PreH16 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))) (PreH17 : (retval = 0)),
  (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) ((candidate_digit + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_7_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z)  (PreH1 : (candidate_count < fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) scan_row scan_column candidate_count ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z)  (PreH1 : (candidate_count < fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  TT && emp 
|--
  “ (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) scan_row scan_column candidate_count ) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_7_1_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z)  (PreH1 : (candidate_count < fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) scan_row scan_column candidate_count )
.

Definition search_best_sudoku_score_entail_wit_7_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z)  (PreH1 : (candidate_count >= fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) row col fewest_candidates ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z)  (PreH1 : (candidate_count >= fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  TT && emp 
|--
  “ (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) row col fewest_candidates ) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_7_2_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z)  (PreH1 : (candidate_count >= fewest_candidates)) (PreH2 : (candidate_digit > 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column < 9)) (PreH11 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH12 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) row col fewest_candidates )
.

Definition search_best_sudoku_score_entail_wit_7_3 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) <> 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) row col fewest_candidates ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) <> 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  TT && emp 
|--
  “ (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) row col fewest_candidates ) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_7_3_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) <> 0)) (PreH2 : (scan_column < 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row < 9)) (PreH9 : (0 <= scan_column)) (PreH10 : (scan_column <= 9)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (BlankWithFewestLegalDigitsInPrefix b scan_row (scan_column + 1 ) row col fewest_candidates )
.

Definition search_best_sudoku_score_entail_wit_8 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
|--
  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= (scan_row + 1 )) ”
  &&  “ ((scan_row + 1 ) <= 9) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b (scan_row + 1 ) 0 row col fewest_candidates ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  TT && emp 
|--
  “ (BlankWithFewestLegalDigitsInPrefix b (scan_row + 1 ) 0 row col fewest_candidates ) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_8_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (BlankWithFewestLegalDigitsInPrefix b (scan_row + 1 ) 0 row col fewest_candidates )
.

Definition search_best_sudoku_score_entail_wit_9 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row = (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (0) (0))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row = (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  TT && emp 
|--
  “ (0 = (score_of_scanned_cells (b) (0) (0))) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_9_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row = (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (0 = (score_of_scanned_cells (b) (0) (0)))
.

Definition search_best_sudoku_score_entail_wit_9_split_goal_2 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row = (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )
.

Definition search_best_sudoku_score_entail_wit_10 :=
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (total_score: Z)  (PreH1 : (scan_row < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row <= 9)) (PreH7 : (total_score = (score_of_scanned_cells (b) (scan_row) (0)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (scan_row) (0))) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_11_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  TT && emp 
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_11_1_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_11_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  TT && emp 
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_11_2_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_column ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_11_3 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  TT && emp 
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_11_3_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_11_4 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  TT && emp 
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_11_4_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_column ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_11_5 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  TT && emp 
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_11_5_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + (8 - scan_row ) ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_11_6 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= (scan_column + 1 )) ”
  &&  “ ((scan_column + 1 ) <= 9) ”
  &&  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  TT && emp 
|--
  “ ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 )))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_11_6_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  ((total_score + (((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)) * (6 + scan_row ) ) ) = (score_of_scanned_cells (b) (scan_row) ((scan_column + 1 ))))
.

Definition search_best_sudoku_score_entail_wit_12 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= (scan_row + 1 )) ”
  &&  “ ((scan_row + 1 ) <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) ((scan_row + 1 )) (0))) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  TT && emp 
|--
  “ (total_score = (score_of_scanned_cells (b) ((scan_row + 1 )) (0))) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_12_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (scan_column: Z) (total_score: Z)  (PreH1 : (scan_column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row < 9)) (PreH7 : (0 <= scan_column)) (PreH8 : (scan_column <= 9)) (PreH9 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (total_score = (score_of_scanned_cells (b) ((scan_row + 1 )) (0)))
.

Definition search_best_sudoku_score_entail_wit_13 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col 1 best_score ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  TT && emp 
|--
  “ (BestCompletionScoreBelowDigit b row col 1 (-1) ) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (col < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= row) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_13_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (BestCompletionScoreBelowDigit b row col 1 (-1) )
.

Definition search_best_sudoku_score_entail_wit_13_split_goal_2 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  ((board_cell (b) (row) (col)) = 0)
.

Definition search_best_sudoku_score_entail_wit_13_split_goal_3 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (col < 9)
.

Definition search_best_sudoku_score_entail_wit_13_split_goal_4 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (0 <= col)
.

Definition search_best_sudoku_score_entail_wit_13_split_goal_5 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (row < 9)
.

Definition search_best_sudoku_score_entail_wit_13_split_goal_6 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (best_score: Z) (total_score: Z)  (PreH1 : (row <> (-1))) (PreH2 : (scan_row >= 9)) (PreH3 : (best_score = (-1))) (PreH4 : (total_score = 0)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= scan_row)) (PreH8 : (scan_row <= 9)) (PreH9 : (BlankWithFewestLegalDigitsInPrefix b scan_row 0 row col fewest_candidates )),
  (0 <= row)
.

Definition search_best_sudoku_score_entail_wit_14_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit )) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_14_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit )) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_15_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b row col candidate_digit ) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_15_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b row col candidate_digit ) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_entail_wit_16_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 > best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= (candidate_digit + 1 )) ”
  &&  “ ((candidate_digit + 1 ) <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) retval_2 ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 > best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  TT && emp 
|--
  “ (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) retval_2 ) ”
  &&  “ (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) = b) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_16_1_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 > best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) retval_2 )
.

Definition search_best_sudoku_score_entail_wit_16_1_split_goal_2 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 > best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) = b)
.

Definition search_best_sudoku_score_entail_wit_16_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 <= best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= (candidate_digit + 1 )) ”
  &&  “ ((candidate_digit + 1 ) <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) best_score ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 <= best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  TT && emp 
|--
  “ (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) best_score ) ”
  &&  “ (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) = b) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_16_2_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 <= best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) best_score )
.

Definition search_best_sudoku_score_entail_wit_16_2_split_goal_2 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 <= best_score)) (PreH2 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH3 : (retval = 1)) (PreH4 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH5 : (candidate_digit <= 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (NonzeroDigitsRespectSudokuRules b )) (PreH8 : (0 <= row)) (PreH9 : (row < 9)) (PreH10 : (0 <= col)) (PreH11 : (col < 9)) (PreH12 : ((board_cell (b) (row) (col)) = 0)) (PreH13 : (1 <= candidate_digit)) (PreH14 : (candidate_digit <= 10)) (PreH15 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH16 : (retval <> 0)),
  (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (0) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)))) = b)
.

Definition search_best_sudoku_score_entail_wit_16_3 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= (candidate_digit + 1 )) ”
  &&  “ ((candidate_digit + 1 ) <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) best_score ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  TT && emp 
|--
  “ (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) best_score ) ”
  &&  emp
).

Definition search_best_sudoku_score_entail_wit_16_3_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox b row col candidate_digit ))) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval = 0)),
  (BestCompletionScoreBelowDigit b row col (candidate_digit + 1 ) best_score )
.

Definition search_best_sudoku_score_return_wit_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z)  (PreH1 : (candidate_digit > 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= col)) (PreH7 : (col < 9)) (PreH8 : ((board_cell (b) (row) (col)) = 0)) (PreH9 : (1 <= candidate_digit)) (PreH10 : (candidate_digit <= 10)) (PreH11 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  (IntArray2.full board 9 9 b )
|--
  “ (MaximumSudokuScore b best_score ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z)  (PreH1 : (candidate_digit > 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= col)) (PreH7 : (col < 9)) (PreH8 : ((board_cell (b) (row) (col)) = 0)) (PreH9 : (1 <= candidate_digit)) (PreH10 : (candidate_digit <= 10)) (PreH11 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  TT && emp 
|--
  “ (MaximumSudokuScore b best_score ) ”
  &&  emp
).

Definition search_best_sudoku_score_return_wit_1_split_goal_1 :=
forall (b: (@list (@list Z))) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z)  (PreH1 : (candidate_digit > 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= col)) (PreH7 : (col < 9)) (PreH8 : ((board_cell (b) (row) (col)) = 0)) (PreH9 : (1 <= candidate_digit)) (PreH10 : (candidate_digit <= 10)) (PreH11 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  (MaximumSudokuScore b best_score )
.

Definition search_best_sudoku_score_return_wit_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (total_score: Z)  (PreH1 : (scan_row >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row <= 9)) (PreH7 : (total_score = (score_of_scanned_cells (b) (scan_row) (0)))),
  (IntArray2.full board 9 9 b )
|--
  “ (MaximumSudokuScore b total_score ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (scan_row: Z) (total_score: Z)  (PreH1 : (scan_row >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row <= 9)) (PreH7 : (total_score = (score_of_scanned_cells (b) (scan_row) (0)))),
  TT && emp 
|--
  “ (MaximumSudokuScore b total_score ) ”
  &&  emp
).

Definition search_best_sudoku_score_return_wit_2_split_goal_1 :=
forall (b: (@list (@list Z))) (scan_row: Z) (total_score: Z)  (PreH1 : (scan_row >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH5 : (0 <= scan_row)) (PreH6 : (scan_row <= 9)) (PreH7 : (total_score = (score_of_scanned_cells (b) (scan_row) (0)))),
  (MaximumSudokuScore b total_score )
.

Definition search_best_sudoku_score_partial_solve_wit_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (best_score: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : (scan_column < 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column <= 9)) (PreH10 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )),
  (IntArray2.full board 9 9 b )
|--
  “ (scan_column < 9) ”
  &&  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column <= 9) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  ((((board + (scan_row * (9 * sizeof(INT)))) + (scan_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_row * (9 * sizeof(INT)))) scan_column 0 9 (Znth scan_row b inhabitant) )
  **  (IntArray2.missing_i board scan_row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_2_pure :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (candidate_digit <= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column < 9)) (PreH10 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH12 : (1 <= candidate_digit)) (PreH13 : (candidate_digit <= 10)) (PreH14 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (SudokuBoardShape b ) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (candidate_digit <= 9)) (PreH24 : (best_score = (-1))) (PreH25 : (total_score = 0)) (PreH26 : (SudokuBoardWithDigitsOrBlanks b )) (PreH27 : (NonzeroDigitsRespectSudokuRules b )) (PreH28 : (0 <= scan_row)) (PreH29 : (scan_row < 9)) (PreH30 : (0 <= scan_column)) (PreH31 : (scan_column < 9)) (PreH32 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH33 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH34 : (1 <= candidate_digit)) (PreH35 : (candidate_digit <= 10)) (PreH36 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
).

Definition search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (candidate_digit <= 9)) (PreH24 : (best_score = (-1))) (PreH25 : (total_score = 0)) (PreH26 : (SudokuBoardWithDigitsOrBlanks b )) (PreH27 : (NonzeroDigitsRespectSudokuRules b )) (PreH28 : (0 <= scan_row)) (PreH29 : (scan_row < 9)) (PreH30 : (0 <= scan_column)) (PreH31 : (scan_column < 9)) (PreH32 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH33 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH34 : (1 <= candidate_digit)) (PreH35 : (candidate_digit <= 10)) (PreH36 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
.

Definition search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (candidate_digit <= 9)) (PreH24 : (best_score = (-1))) (PreH25 : (total_score = 0)) (PreH26 : (SudokuBoardWithDigitsOrBlanks b )) (PreH27 : (NonzeroDigitsRespectSudokuRules b )) (PreH28 : (0 <= scan_row)) (PreH29 : (scan_row < 9)) (PreH30 : (0 <= scan_column)) (PreH31 : (scan_column < 9)) (PreH32 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH33 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH34 : (1 <= candidate_digit)) (PreH35 : (candidate_digit <= 10)) (PreH36 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
.

Definition search_best_sudoku_score_partial_solve_wit_2_aux :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (total_score: Z)  (PreH1 : (candidate_digit <= 9)) (PreH2 : (best_score = (-1))) (PreH3 : (total_score = 0)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= scan_row)) (PreH7 : (scan_row < 9)) (PreH8 : (0 <= scan_column)) (PreH9 : (scan_column < 9)) (PreH10 : ((board_cell (b) (scan_row) (scan_column)) = 0)) (PreH11 : (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates )) (PreH12 : (1 <= candidate_digit)) (PreH13 : (candidate_digit <= 10)) (PreH14 : (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (best_score = (-1)) ”
  &&  “ (total_score = 0) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column < 9) ”
  &&  “ ((board_cell (b) (scan_row) (scan_column)) = 0) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b scan_row scan_column row col fewest_candidates ) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (candidate_count = (count_legal_digits_below (b) (scan_row) (scan_column) (candidate_digit))) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_2 := search_best_sudoku_score_partial_solve_wit_2_pure -> search_best_sudoku_score_partial_solve_wit_2_aux.

Definition search_best_sudoku_score_partial_solve_wit_3 :=
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) < (8 - scan_row )) ”
  &&  “ (scan_column >= (8 - scan_row )) ”
  &&  “ ((8 - scan_row ) < scan_row) ”
  &&  “ (scan_column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column))) ”
  &&  ((((board + (scan_row * (9 * sizeof(INT)))) + (scan_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_row * (9 * sizeof(INT)))) scan_column 0 9 (Znth scan_row b inhabitant) )
  **  (IntArray2.missing_i board scan_row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_4 :=
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) < scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) < scan_row) ”
  &&  “ (scan_column >= scan_row) ”
  &&  “ ((8 - scan_row ) >= scan_row) ”
  &&  “ (scan_column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column))) ”
  &&  ((((board + (scan_row * (9 * sizeof(INT)))) + (scan_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_row * (9 * sizeof(INT)))) scan_column 0 9 (Znth scan_row b inhabitant) )
  **  (IntArray2.missing_i board scan_row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_5 :=
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) >= scan_column) ”
  &&  “ (scan_column < (8 - scan_row )) ”
  &&  “ ((8 - scan_row ) < scan_row) ”
  &&  “ (scan_column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column))) ”
  &&  ((((board + (scan_row * (9 * sizeof(INT)))) + (scan_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_row * (9 * sizeof(INT)))) scan_column 0 9 (Znth scan_row b inhabitant) )
  **  (IntArray2.missing_i board scan_row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_6 :=
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_column)) (PreH2 : (scan_column < scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) >= scan_column) ”
  &&  “ (scan_column < scan_row) ”
  &&  “ ((8 - scan_row ) >= scan_row) ”
  &&  “ (scan_column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column))) ”
  &&  ((((board + (scan_row * (9 * sizeof(INT)))) + (scan_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_row * (9 * sizeof(INT)))) scan_column 0 9 (Znth scan_row b inhabitant) )
  **  (IntArray2.missing_i board scan_row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_7 :=
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= (8 - scan_row ))) (PreH2 : (scan_column >= (8 - scan_row ))) (PreH3 : ((8 - scan_row ) < scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) >= (8 - scan_row )) ”
  &&  “ (scan_column >= (8 - scan_row )) ”
  &&  “ ((8 - scan_row ) < scan_row) ”
  &&  “ (scan_column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column))) ”
  &&  ((((board + (scan_row * (9 * sizeof(INT)))) + (scan_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_row * (9 * sizeof(INT)))) scan_column 0 9 (Znth scan_row b inhabitant) )
  **  (IntArray2.missing_i board scan_row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_8 :=
forall (b: (@list (@list Z))) (board: Z) (scan_row: Z) (scan_column: Z) (total_score: Z)  `(Inhabited (@list Z)) (PreH1 : ((8 - scan_column ) >= scan_row)) (PreH2 : (scan_column >= scan_row)) (PreH3 : ((8 - scan_row ) >= scan_row)) (PreH4 : (scan_column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 )) (PreH8 : (0 <= scan_row)) (PreH9 : (scan_row < 9)) (PreH10 : (0 <= scan_column)) (PreH11 : (scan_column <= 9)) (PreH12 : (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column)))),
  (IntArray2.full board 9 9 b )
|--
  “ ((8 - scan_column ) >= scan_row) ”
  &&  “ (scan_column >= scan_row) ”
  &&  “ ((8 - scan_row ) >= scan_row) ”
  &&  “ (scan_column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ) ”
  &&  “ (0 <= scan_row) ”
  &&  “ (scan_row < 9) ”
  &&  “ (0 <= scan_column) ”
  &&  “ (scan_column <= 9) ”
  &&  “ (total_score = (score_of_scanned_cells (b) (scan_row) (scan_column))) ”
  &&  ((((board + (scan_row * (9 * sizeof(INT)))) + (scan_column * sizeof(INT)))) # Int  |-> ((@Znth Z) (scan_column) ((Znth scan_row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (scan_row * (9 * sizeof(INT)))) scan_column 0 9 (Znth scan_row b inhabitant) )
  **  (IntArray2.missing_i board scan_row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_9_pure :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (candidate_digit <= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= col)) (PreH7 : (col < 9)) (PreH8 : ((board_cell (b) (row) (col)) = 0)) (PreH9 : (1 <= candidate_digit)) (PreH10 : (candidate_digit <= 10)) (PreH11 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (SudokuBoardShape b ) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (candidate_digit <= 9)) (PreH24 : (SudokuBoardWithDigitsOrBlanks b )) (PreH25 : (NonzeroDigitsRespectSudokuRules b )) (PreH26 : (0 <= row)) (PreH27 : (row < 9)) (PreH28 : (0 <= col)) (PreH29 : (col < 9)) (PreH30 : ((board_cell (b) (row) (col)) = 0)) (PreH31 : (1 <= candidate_digit)) (PreH32 : (candidate_digit <= 10)) (PreH33 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
).

Definition search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (candidate_digit <= 9)) (PreH24 : (SudokuBoardWithDigitsOrBlanks b )) (PreH25 : (NonzeroDigitsRespectSudokuRules b )) (PreH26 : (0 <= row)) (PreH27 : (row < 9)) (PreH28 : (0 <= col)) (PreH29 : (col < 9)) (PreH30 : ((board_cell (b) (row) (col)) = 0)) (PreH31 : (1 <= candidate_digit)) (PreH32 : (candidate_digit <= 10)) (PreH33 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
.

Definition search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z)  (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (candidate_digit <= 9)) (PreH24 : (SudokuBoardWithDigitsOrBlanks b )) (PreH25 : (NonzeroDigitsRespectSudokuRules b )) (PreH26 : (0 <= row)) (PreH27 : (row < 9)) (PreH28 : (0 <= col)) (PreH29 : (col < 9)) (PreH30 : ((board_cell (b) (row) (col)) = 0)) (PreH31 : (1 <= candidate_digit)) (PreH32 : (candidate_digit <= 10)) (PreH33 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
.

Definition search_best_sudoku_score_partial_solve_wit_9_aux :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z)  (PreH1 : (candidate_digit <= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (NonzeroDigitsRespectSudokuRules b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= col)) (PreH7 : (col < 9)) (PreH8 : ((board_cell (b) (row) (col)) = 0)) (PreH9 : (1 <= candidate_digit)) (PreH10 : (candidate_digit <= 10)) (PreH11 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_9 := search_best_sudoku_score_partial_solve_wit_9_pure -> search_best_sudoku_score_partial_solve_wit_9_aux.

Definition search_best_sudoku_score_partial_solve_wit_10 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval <> 0)),
  (IntArray2.full board 9 9 b )
|--
  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b row col candidate_digit ) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  “ (retval <> 0) ”
  &&  ((((board + (row * (9 * sizeof(INT)))) + (col * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (board + (row * (9 * sizeof(INT)))) col 0 9 (Znth row b inhabitant) )
  **  (IntArray2.missing_i board row 0 9 9 b )
.

Definition search_best_sudoku_score_partial_solve_wit_11_pure :=
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (NonzeroDigitsRespectSudokuRules ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
  &&  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (retval = 1)) (PreH24 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH25 : (candidate_digit <= 9)) (PreH26 : (SudokuBoardWithDigitsOrBlanks b )) (PreH27 : (NonzeroDigitsRespectSudokuRules b )) (PreH28 : (0 <= row)) (PreH29 : (row < 9)) (PreH30 : (0 <= col)) (PreH31 : (col < 9)) (PreH32 : ((board_cell (b) (row) (col)) = 0)) (PreH33 : (1 <= candidate_digit)) (PreH34 : (candidate_digit <= 10)) (PreH35 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH36 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
  &&  “ (NonzeroDigitsRespectSudokuRules ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
).

Definition search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (retval = 1)) (PreH24 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH25 : (candidate_digit <= 9)) (PreH26 : (SudokuBoardWithDigitsOrBlanks b )) (PreH27 : (NonzeroDigitsRespectSudokuRules b )) (PreH28 : (0 <= row)) (PreH29 : (row < 9)) (PreH30 : (0 <= col)) (PreH31 : (col < 9)) (PreH32 : ((board_cell (b) (row) (col)) = 0)) (PreH33 : (1 <= candidate_digit)) (PreH34 : (candidate_digit <= 10)) (PreH35 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH36 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
.

Definition search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (retval = 1)) (PreH24 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH25 : (candidate_digit <= 9)) (PreH26 : (SudokuBoardWithDigitsOrBlanks b )) (PreH27 : (NonzeroDigitsRespectSudokuRules b )) (PreH28 : (0 <= row)) (PreH29 : (row < 9)) (PreH30 : (0 <= col)) (PreH31 : (col < 9)) (PreH32 : ((board_cell (b) (row) (col)) = 0)) (PreH33 : (1 <= candidate_digit)) (PreH34 : (candidate_digit <= 10)) (PreH35 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH36 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
.

Definition search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_3 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (fewest_candidates: Z) (scan_row: Z) (scan_column: Z) (candidate_digit: Z) (candidate_count: Z) (best_score: Z) (completion_score: Z) (total_score: Z) (edge_distance: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (edge_distance <= INT_MAX)) (PreH2 : (total_score <= INT_MAX)) (PreH3 : (completion_score <= INT_MAX)) (PreH4 : (best_score <= INT_MAX)) (PreH5 : (candidate_count <= INT_MAX)) (PreH6 : (candidate_digit <= INT_MAX)) (PreH7 : (scan_column <= INT_MAX)) (PreH8 : (scan_row <= INT_MAX)) (PreH9 : (fewest_candidates <= INT_MAX)) (PreH10 : (col <= INT_MAX)) (PreH11 : (row <= INT_MAX)) (PreH12 : (edge_distance >= INT_MIN)) (PreH13 : (total_score >= INT_MIN)) (PreH14 : (completion_score >= INT_MIN)) (PreH15 : (best_score >= INT_MIN)) (PreH16 : (candidate_count >= INT_MIN)) (PreH17 : (candidate_digit >= INT_MIN)) (PreH18 : (scan_column >= INT_MIN)) (PreH19 : (scan_row >= INT_MIN)) (PreH20 : (fewest_candidates >= INT_MIN)) (PreH21 : (col >= INT_MIN)) (PreH22 : (row >= INT_MIN)) (PreH23 : (retval = 1)) (PreH24 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH25 : (candidate_digit <= 9)) (PreH26 : (SudokuBoardWithDigitsOrBlanks b )) (PreH27 : (NonzeroDigitsRespectSudokuRules b )) (PreH28 : (0 <= row)) (PreH29 : (row < 9)) (PreH30 : (0 <= col)) (PreH31 : (col < 9)) (PreH32 : ((board_cell (b) (row) (col)) = 0)) (PreH33 : (1 <= candidate_digit)) (PreH34 : (candidate_digit <= 10)) (PreH35 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH36 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "fewest_candidates" ) )) # Int  |-> fewest_candidates)
  **  ((( &( "scan_row" ) )) # Int  |-> scan_row)
  **  ((( &( "scan_column" ) )) # Int  |-> scan_column)
  **  ((( &( "candidate_digit" ) )) # Int  |-> candidate_digit)
  **  ((( &( "candidate_count" ) )) # Int  |-> candidate_count)
  **  ((( &( "best_score" ) )) # Int  |-> best_score)
  **  ((( &( "completion_score" ) )) # Int  |-> completion_score)
  **  ((( &( "total_score" ) )) # Int  |-> total_score)
  **  ((( &( "edge_distance" ) )) # Int  |-> edge_distance)
  **  ((( &( "board" ) )) # Ptr  |-> board)
|--
  “ (NonzeroDigitsRespectSudokuRules ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
.

Definition search_best_sudoku_score_partial_solve_wit_11_aux :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH3 : (candidate_digit <= 9)) (PreH4 : (SudokuBoardWithDigitsOrBlanks b )) (PreH5 : (NonzeroDigitsRespectSudokuRules b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= col)) (PreH9 : (col < 9)) (PreH10 : ((board_cell (b) (row) (col)) = 0)) (PreH11 : (1 <= candidate_digit)) (PreH12 : (candidate_digit <= 10)) (PreH13 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH14 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
|--
  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
  &&  “ (NonzeroDigitsRespectSudokuRules ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) ) ”
  &&  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b row col candidate_digit ) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
.

Definition search_best_sudoku_score_partial_solve_wit_11 := search_best_sudoku_score_partial_solve_wit_11_pure -> search_best_sudoku_score_partial_solve_wit_11_aux.

Definition search_best_sudoku_score_partial_solve_wit_12 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (col: Z) (candidate_digit: Z) (best_score: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 )) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox b row col candidate_digit )) (PreH4 : (candidate_digit <= 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (NonzeroDigitsRespectSudokuRules b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= col)) (PreH10 : (col < 9)) (PreH11 : ((board_cell (b) (row) (col)) = 0)) (PreH12 : (1 <= candidate_digit)) (PreH13 : (candidate_digit <= 10)) (PreH14 : (BestCompletionScoreBelowDigit b row col candidate_digit best_score )) (PreH15 : (retval <> 0)),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
|--
  “ (MaximumSudokuScore ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) retval_2 ) ”
  &&  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox b row col candidate_digit ) ”
  &&  “ (candidate_digit <= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= col) ”
  &&  “ (col < 9) ”
  &&  “ ((board_cell (b) (row) (col)) = 0) ”
  &&  “ (1 <= candidate_digit) ”
  &&  “ (candidate_digit <= 10) ”
  &&  “ (BestCompletionScoreBelowDigit b row col candidate_digit best_score ) ”
  &&  “ (retval <> 0) ”
  &&  ((((board + (row * (9 * sizeof(INT)))) + (col * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (board + (row * (9 * sizeof(INT)))) col 0 9 (Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) inhabitant) )
  **  (IntArray2.missing_i board row 0 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (candidate_digit) ((Znth row b inhabitant)))) (b)) )
.

(*----- Function solve_target_sudoku -----*)

Definition solve_target_sudoku_safety_wit_1 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  ((( &( "row" ) )) # Int  |->_)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_target_sudoku_safety_wit_2 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  ((( &( "column" ) )) # Int  |->_)
  **  ((( &( "row" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_target_sudoku_safety_wit_3 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  ((( &( "given_digit" ) )) # Int  |->_)
  **  ((( &( "column" ) )) # Int  |-> 0)
  **  ((( &( "row" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_target_sudoku_safety_wit_4 :=
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  ((( &( "digit_fits" ) )) # Int  |->_)
  **  ((( &( "given_digit" ) )) # Int  |-> 0)
  **  ((( &( "column" ) )) # Int  |-> 0)
  **  ((( &( "row" ) )) # Int  |-> 0)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_target_sudoku_safety_wit_5 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (SudokuBoardWithDigitsOrBlanks b )) (PreH2 : (0 <= row)) (PreH3 : (row <= 9)) (PreH4 : (ScannedCluesRespectSudokuRules b row 0 )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition solve_target_sudoku_safety_wit_6 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (row < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row <= 9)) (PreH5 : (ScannedCluesRespectSudokuRules b row 0 )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_target_sudoku_safety_wit_7 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (SudokuBoardWithDigitsOrBlanks b )) (PreH2 : (0 <= row)) (PreH3 : (row < 9)) (PreH4 : (0 <= column)) (PreH5 : (column <= 9)) (PreH6 : (ScannedCluesRespectSudokuRules b row column )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition solve_target_sudoku_safety_wit_8 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (column < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= column)) (PreH6 : (column <= 9)) (PreH7 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_target_sudoku_safety_wit_9 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_target_sudoku_safety_wit_10 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> retval)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ False ”
.

Definition solve_target_sudoku_safety_wit_11 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> retval)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ False ”
.

Definition solve_target_sudoku_safety_wit_12 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> retval)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solve_target_sudoku_safety_wit_13 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> retval)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_target_sudoku_safety_wit_14 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> retval)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition solve_target_sudoku_safety_wit_15 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> retval)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_target_sudoku_safety_wit_16 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) = 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition solve_target_sudoku_safety_wit_17 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) = 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_target_sudoku_safety_wit_18 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= column)) (PreH6 : (column <= 9)) (PreH7 : (ScannedCluesRespectSudokuRules b row column )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition solve_target_sudoku_safety_wit_19 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= column)) (PreH6 : (column <= 9)) (PreH7 : (ScannedCluesRespectSudokuRules b row column )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_target_sudoku_entail_wit_1 :=
(
forall (b: (@list (@list Z))) (board: Z)  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b 0 0 ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z)))  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  TT && emp 
|--
  “ (ScannedCluesRespectSudokuRules b 0 0 ) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  emp
).

Definition solve_target_sudoku_entail_wit_1_split_goal_1 :=
forall (b: (@list (@list Z)))  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  (ScannedCluesRespectSudokuRules b 0 0 )
.

Definition solve_target_sudoku_entail_wit_1_split_goal_2 :=
forall (b: (@list (@list Z)))  (PreH1 : (SudokuBoardShape b )) (PreH2 : forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9)))),
  (SudokuBoardWithDigitsOrBlanks b )
.

Definition solve_target_sudoku_entail_wit_2 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z)  (PreH1 : (row < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row <= 9)) (PreH5 : (ScannedCluesRespectSudokuRules b row 0 )),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row 0 ) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition solve_target_sudoku_entail_wit_3_1 :=
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row (column + 1 ) ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  TT && emp 
|--
  “ (ScannedCluesRespectSudokuRules b row (column + 1 ) ) ”
  &&  “ (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) = b) ”
  &&  emp
).

Definition solve_target_sudoku_entail_wit_3_1_split_goal_1 :=
forall (b: (@list (@list Z))) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (ScannedCluesRespectSudokuRules b row (column + 1 ) )
.

Definition solve_target_sudoku_entail_wit_3_1_split_goal_2 :=
forall (b: (@list (@list Z))) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) = b)
.

Definition solve_target_sudoku_entail_wit_3_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) = 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row (column + 1 ) ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (column: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) = 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  TT && emp 
|--
  “ (ScannedCluesRespectSudokuRules b row (column + 1 ) ) ”
  &&  emp
).

Definition solve_target_sudoku_entail_wit_3_2_split_goal_1 :=
forall (b: (@list (@list Z))) (column: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) = 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (ScannedCluesRespectSudokuRules b row (column + 1 ) )
.

Definition solve_target_sudoku_entail_wit_4 :=
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z)  (PreH1 : (column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= column)) (PreH6 : (column <= 9)) (PreH7 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= (row + 1 )) ”
  &&  “ ((row + 1 ) <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b (row + 1 ) 0 ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (column: Z) (row: Z)  (PreH1 : (column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= column)) (PreH6 : (column <= 9)) (PreH7 : (ScannedCluesRespectSudokuRules b row column )),
  TT && emp 
|--
  “ (ScannedCluesRespectSudokuRules b (row + 1 ) 0 ) ”
  &&  emp
).

Definition solve_target_sudoku_entail_wit_4_split_goal_1 :=
forall (b: (@list (@list Z))) (column: Z) (row: Z)  (PreH1 : (column >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= column)) (PreH6 : (column <= 9)) (PreH7 : (ScannedCluesRespectSudokuRules b row column )),
  (ScannedCluesRespectSudokuRules b (row + 1 ) 0 )
.

Definition solve_target_sudoku_return_wit_1 :=
forall (b: (@list (@list Z))) (board: Z) (row: Z) (retval: Z)  (PreH1 : (MaximumSudokuScore b retval )) (PreH2 : (row >= 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row <= 9)) (PreH6 : (ScannedCluesRespectSudokuRules b row 0 )),
  (IntArray2.full board 9 9 b )
|--
  “ (MaximumSudokuScore b retval ) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition solve_target_sudoku_return_wit_2 :=
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) )
|--
  “ (MaximumSudokuScore b (-1) ) ”
  &&  (IntArray2.full board 9 9 b )
) \/
(
forall (b: (@list (@list Z))) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  TT && emp 
|--
  “ (MaximumSudokuScore b (-1) ) ”
  &&  “ (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) = b) ”
  &&  emp
).

Definition solve_target_sudoku_return_wit_2_split_goal_1 :=
forall (b: (@list (@list Z))) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (MaximumSudokuScore b (-1) )
.

Definition solve_target_sudoku_return_wit_2_split_goal_2 :=
forall (b: (@list (@list Z))) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH4 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH5 : (column < 9)) (PreH6 : (SudokuBoardWithDigitsOrBlanks b )) (PreH7 : (0 <= row)) (PreH8 : (row < 9)) (PreH9 : (0 <= column)) (PreH10 : (column <= 9)) (PreH11 : (ScannedCluesRespectSudokuRules b row column )),
  (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ((Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant)))) (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)))) = b)
.

Definition solve_target_sudoku_partial_solve_wit_1 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (column < 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row < 9)) (PreH5 : (0 <= column)) (PreH6 : (column <= 9)) (PreH7 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
|--
  “ (column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row column ) ”
  &&  ((((board + (row * (9 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  (IntArray.missing_i (board + (row * (9 * sizeof(INT)))) column 0 9 (Znth row b inhabitant) )
  **  (IntArray2.missing_i board row 0 9 9 b )
.

Definition solve_target_sudoku_partial_solve_wit_2 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 b )
|--
  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0) ”
  &&  “ (column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row column ) ”
  &&  ((((board + (row * (9 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (board + (row * (9 * sizeof(INT)))) column 0 9 (Znth row b inhabitant) )
  **  (IntArray2.missing_i board row 0 9 9 b )
.

Definition solve_target_sudoku_partial_solve_wit_3_pure :=
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= 9) ”
  &&  “ (1 <= ((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
  &&  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) ) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH10 : (column < 9)) (PreH11 : (SudokuBoardWithDigitsOrBlanks b )) (PreH12 : (0 <= row)) (PreH13 : (row < 9)) (PreH14 : (0 <= column)) (PreH15 : (column <= 9)) (PreH16 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
  &&  “ (1 <= ((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= 9) ”
).

Definition solve_target_sudoku_partial_solve_wit_3_pure_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH10 : (column < 9)) (PreH11 : (SudokuBoardWithDigitsOrBlanks b )) (PreH12 : (0 <= row)) (PreH13 : (row < 9)) (PreH14 : (0 <= column)) (PreH15 : (column <= 9)) (PreH16 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) ) ”
.

Definition solve_target_sudoku_partial_solve_wit_3_pure_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH10 : (column < 9)) (PreH11 : (SudokuBoardWithDigitsOrBlanks b )) (PreH12 : (0 <= row)) (PreH13 : (row < 9)) (PreH14 : (0 <= column)) (PreH15 : (column <= 9)) (PreH16 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
.

Definition solve_target_sudoku_partial_solve_wit_3_pure_split_goal_3 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH10 : (column < 9)) (PreH11 : (SudokuBoardWithDigitsOrBlanks b )) (PreH12 : (0 <= row)) (PreH13 : (row < 9)) (PreH14 : (0 <= column)) (PreH15 : (column <= 9)) (PreH16 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (1 <= ((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ”
.

Definition solve_target_sudoku_partial_solve_wit_3_pure_split_goal_4 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (digit_fits: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH10 : (column < 9)) (PreH11 : (SudokuBoardWithDigitsOrBlanks b )) (PreH12 : (0 <= row)) (PreH13 : (row < 9)) (PreH14 : (0 <= column)) (PreH15 : (column <= 9)) (PreH16 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> ((@Znth Z) (column) ((Znth row b inhabitant)) (0)))
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
|--
  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= 9) ”
.

Definition solve_target_sudoku_partial_solve_wit_3_aux :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH2 : (column < 9)) (PreH3 : (SudokuBoardWithDigitsOrBlanks b )) (PreH4 : (0 <= row)) (PreH5 : (row < 9)) (PreH6 : (0 <= column)) (PreH7 : (column <= 9)) (PreH8 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
|--
  “ (SudokuBoardShape ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col))) /\ ((board_cell (((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b))) (board_row) (board_col)) <= 9))) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= column) ”
  &&  “ (column < 9) ”
  &&  “ (1 <= ((@Znth Z) (column) ((Znth row b inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <= 9) ”
  &&  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0) ”
  &&  “ (column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row column ) ”
  &&  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
.

Definition solve_target_sudoku_partial_solve_wit_3 := solve_target_sudoku_partial_solve_wit_3_pure -> solve_target_sudoku_partial_solve_wit_3_aux.

Definition solve_target_sudoku_partial_solve_wit_4 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 0)) (PreH2 : ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ))) (PreH3 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH4 : (column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= column)) (PreH9 : (column <= 9)) (PreH10 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
|--
  “ (retval = 0) ”
  &&  “ ~((DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) ”
  &&  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0) ”
  &&  “ (column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row column ) ”
  &&  ((((board + (row * (9 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (board + (row * (9 * sizeof(INT)))) column 0 9 (Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant) )
  **  (IntArray2.missing_i board row 0 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
.

Definition solve_target_sudoku_partial_solve_wit_5 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (row: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = 1)) (PreH2 : (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) )) (PreH3 : (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0)) (PreH4 : (column < 9)) (PreH5 : (SudokuBoardWithDigitsOrBlanks b )) (PreH6 : (0 <= row)) (PreH7 : (row < 9)) (PreH8 : (0 <= column)) (PreH9 : (column <= 9)) (PreH10 : (ScannedCluesRespectSudokuRules b row column )),
  (IntArray2.full board 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
|--
  “ (retval = 1) ”
  &&  “ (DigitAbsentFromRowColumnAndBox ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) row column ((@Znth Z) (column) ((Znth row b inhabitant)) (0)) ) ”
  &&  “ (((@Znth Z) (column) ((Znth row b inhabitant)) (0)) <> 0) ”
  &&  “ (column < 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row < 9) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row column ) ”
  &&  ((((board + (row * (9 * sizeof(INT)))) + (column * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (board + (row * (9 * sizeof(INT)))) column 0 9 (Znth row ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) inhabitant) )
  **  (IntArray2.missing_i board row 0 9 9 ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (column) (0) ((Znth row b inhabitant)))) (b)) )
.

Definition solve_target_sudoku_partial_solve_wit_6_pure :=
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (row >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row <= 9)) (PreH5 : (ScannedCluesRespectSudokuRules b row 0 )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (SudokuBoardShape b ) ”
) \/
(
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (given_digit <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (given_digit >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (row >= 9)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row <= 9)) (PreH13 : (ScannedCluesRespectSudokuRules b row 0 )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
).

Definition solve_target_sudoku_partial_solve_wit_6_pure_split_goal_1 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (given_digit <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (given_digit >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (row >= 9)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row <= 9)) (PreH13 : (ScannedCluesRespectSudokuRules b row 0 )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
.

Definition solve_target_sudoku_partial_solve_wit_6_pure_split_goal_2 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (given_digit <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (given_digit >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (row >= 9)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row <= 9)) (PreH13 : (ScannedCluesRespectSudokuRules b row 0 )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
.

Definition solve_target_sudoku_partial_solve_wit_6_pure_split_goal_3 :=
forall (b: (@list (@list Z))) (board: Z) (column: Z) (given_digit: Z) (digit_fits: Z) (row: Z)  (PreH1 : (row <= INT_MAX)) (PreH2 : (digit_fits <= INT_MAX)) (PreH3 : (given_digit <= INT_MAX)) (PreH4 : (column <= INT_MAX)) (PreH5 : (row >= INT_MIN)) (PreH6 : (digit_fits >= INT_MIN)) (PreH7 : (given_digit >= INT_MIN)) (PreH8 : (column >= INT_MIN)) (PreH9 : (row >= 9)) (PreH10 : (SudokuBoardWithDigitsOrBlanks b )) (PreH11 : (0 <= row)) (PreH12 : (row <= 9)) (PreH13 : (ScannedCluesRespectSudokuRules b row 0 )),
  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "given_digit" ) )) # Int  |-> given_digit)
  **  ((( &( "digit_fits" ) )) # Int  |-> digit_fits)
  **  ((( &( "board" ) )) # Ptr  |-> board)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  (IntArray2.full board 9 9 b )
|--
  “ (NonzeroDigitsRespectSudokuRules b ) ”
.

Definition solve_target_sudoku_partial_solve_wit_6_aux :=
forall (b: (@list (@list Z))) (board: Z) (row: Z)  (PreH1 : (row >= 9)) (PreH2 : (SudokuBoardWithDigitsOrBlanks b )) (PreH3 : (0 <= row)) (PreH4 : (row <= 9)) (PreH5 : (ScannedCluesRespectSudokuRules b row 0 )),
  (IntArray2.full board 9 9 b )
|--
  “ (SudokuBoardShape b ) ”
  &&  “ forall (board_row : Z), forall (board_col : Z), (((((0 <= board_row) /\ (board_row < 9)) /\ (0 <= board_col)) /\ (board_col < 9)) -> ((0 <= (board_cell (b) (board_row) (board_col))) /\ ((board_cell (b) (board_row) (board_col)) <= 9))) ”
  &&  “ (NonzeroDigitsRespectSudokuRules b ) ”
  &&  “ (row >= 9) ”
  &&  “ (SudokuBoardWithDigitsOrBlanks b ) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 9) ”
  &&  “ (ScannedCluesRespectSudokuRules b row 0 ) ”
  &&  (IntArray2.full board 9 9 b )
.

Definition solve_target_sudoku_partial_solve_wit_6 := solve_target_sudoku_partial_solve_wit_6_pure -> solve_target_sudoku_partial_solve_wit_6_aux.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_can_place_digit_safety_wit_1 : can_place_digit_safety_wit_1.
Axiom proof_of_can_place_digit_safety_wit_2 : can_place_digit_safety_wit_2.
Axiom proof_of_can_place_digit_safety_wit_3 : can_place_digit_safety_wit_3.
Axiom proof_of_can_place_digit_safety_wit_4 : can_place_digit_safety_wit_4.
Axiom proof_of_can_place_digit_safety_wit_5 : can_place_digit_safety_wit_5.
Axiom proof_of_can_place_digit_safety_wit_6 : can_place_digit_safety_wit_6.
Axiom proof_of_can_place_digit_safety_wit_7 : can_place_digit_safety_wit_7.
Axiom proof_of_can_place_digit_safety_wit_8 : can_place_digit_safety_wit_8.
Axiom proof_of_can_place_digit_safety_wit_9 : can_place_digit_safety_wit_9.
Axiom proof_of_can_place_digit_safety_wit_10 : can_place_digit_safety_wit_10.
Axiom proof_of_can_place_digit_safety_wit_11 : can_place_digit_safety_wit_11.
Axiom proof_of_can_place_digit_safety_wit_12 : can_place_digit_safety_wit_12.
Axiom proof_of_can_place_digit_safety_wit_13 : can_place_digit_safety_wit_13.
Axiom proof_of_can_place_digit_safety_wit_14 : can_place_digit_safety_wit_14.
Axiom proof_of_can_place_digit_safety_wit_15 : can_place_digit_safety_wit_15.
Axiom proof_of_can_place_digit_safety_wit_16 : can_place_digit_safety_wit_16.
Axiom proof_of_can_place_digit_safety_wit_17 : can_place_digit_safety_wit_17.
Axiom proof_of_can_place_digit_safety_wit_18 : can_place_digit_safety_wit_18.
Axiom proof_of_can_place_digit_safety_wit_19 : can_place_digit_safety_wit_19.
Axiom proof_of_can_place_digit_safety_wit_20 : can_place_digit_safety_wit_20.
Axiom proof_of_can_place_digit_safety_wit_21 : can_place_digit_safety_wit_21.
Axiom proof_of_can_place_digit_safety_wit_22 : can_place_digit_safety_wit_22.
Axiom proof_of_can_place_digit_safety_wit_23 : can_place_digit_safety_wit_23.
Axiom proof_of_can_place_digit_safety_wit_24 : can_place_digit_safety_wit_24.
Axiom proof_of_can_place_digit_safety_wit_25 : can_place_digit_safety_wit_25.
Axiom proof_of_can_place_digit_entail_wit_1 : can_place_digit_entail_wit_1.
Axiom proof_of_can_place_digit_entail_wit_2 : can_place_digit_entail_wit_2.
Axiom proof_of_can_place_digit_entail_wit_3 : can_place_digit_entail_wit_3.
Axiom proof_of_can_place_digit_entail_wit_4 : can_place_digit_entail_wit_4.
Axiom proof_of_can_place_digit_entail_wit_5 : can_place_digit_entail_wit_5.
Axiom proof_of_can_place_digit_entail_wit_6 : can_place_digit_entail_wit_6.
Axiom proof_of_can_place_digit_return_wit_1 : can_place_digit_return_wit_1.
Axiom proof_of_can_place_digit_return_wit_2 : can_place_digit_return_wit_2.
Axiom proof_of_can_place_digit_return_wit_3 : can_place_digit_return_wit_3.
Axiom proof_of_can_place_digit_return_wit_4 : can_place_digit_return_wit_4.
Axiom proof_of_can_place_digit_partial_solve_wit_1 : can_place_digit_partial_solve_wit_1.
Axiom proof_of_can_place_digit_partial_solve_wit_2 : can_place_digit_partial_solve_wit_2.
Axiom proof_of_can_place_digit_partial_solve_wit_3 : can_place_digit_partial_solve_wit_3.
Axiom proof_of_search_best_sudoku_score_safety_wit_1 : search_best_sudoku_score_safety_wit_1.
Axiom proof_of_search_best_sudoku_score_safety_wit_2 : search_best_sudoku_score_safety_wit_2.
Axiom proof_of_search_best_sudoku_score_safety_wit_3 : search_best_sudoku_score_safety_wit_3.
Axiom proof_of_search_best_sudoku_score_safety_wit_4 : search_best_sudoku_score_safety_wit_4.
Axiom proof_of_search_best_sudoku_score_safety_wit_5 : search_best_sudoku_score_safety_wit_5.
Axiom proof_of_search_best_sudoku_score_safety_wit_6 : search_best_sudoku_score_safety_wit_6.
Axiom proof_of_search_best_sudoku_score_safety_wit_7 : search_best_sudoku_score_safety_wit_7.
Axiom proof_of_search_best_sudoku_score_safety_wit_8 : search_best_sudoku_score_safety_wit_8.
Axiom proof_of_search_best_sudoku_score_safety_wit_9 : search_best_sudoku_score_safety_wit_9.
Axiom proof_of_search_best_sudoku_score_safety_wit_10 : search_best_sudoku_score_safety_wit_10.
Axiom proof_of_search_best_sudoku_score_safety_wit_11 : search_best_sudoku_score_safety_wit_11.
Axiom proof_of_search_best_sudoku_score_safety_wit_12 : search_best_sudoku_score_safety_wit_12.
Axiom proof_of_search_best_sudoku_score_safety_wit_13 : search_best_sudoku_score_safety_wit_13.
Axiom proof_of_search_best_sudoku_score_safety_wit_14 : search_best_sudoku_score_safety_wit_14.
Axiom proof_of_search_best_sudoku_score_safety_wit_15 : search_best_sudoku_score_safety_wit_15.
Axiom proof_of_search_best_sudoku_score_safety_wit_16 : search_best_sudoku_score_safety_wit_16.
Axiom proof_of_search_best_sudoku_score_safety_wit_17 : search_best_sudoku_score_safety_wit_17.
Axiom proof_of_search_best_sudoku_score_safety_wit_18 : search_best_sudoku_score_safety_wit_18.
Axiom proof_of_search_best_sudoku_score_safety_wit_19 : search_best_sudoku_score_safety_wit_19.
Axiom proof_of_search_best_sudoku_score_safety_wit_20 : search_best_sudoku_score_safety_wit_20.
Axiom proof_of_search_best_sudoku_score_safety_wit_21 : search_best_sudoku_score_safety_wit_21.
Axiom proof_of_search_best_sudoku_score_safety_wit_22 : search_best_sudoku_score_safety_wit_22.
Axiom proof_of_search_best_sudoku_score_safety_wit_23 : search_best_sudoku_score_safety_wit_23.
Axiom proof_of_search_best_sudoku_score_safety_wit_24 : search_best_sudoku_score_safety_wit_24.
Axiom proof_of_search_best_sudoku_score_safety_wit_25 : search_best_sudoku_score_safety_wit_25.
Axiom proof_of_search_best_sudoku_score_safety_wit_26 : search_best_sudoku_score_safety_wit_26.
Axiom proof_of_search_best_sudoku_score_safety_wit_27 : search_best_sudoku_score_safety_wit_27.
Axiom proof_of_search_best_sudoku_score_safety_wit_28 : search_best_sudoku_score_safety_wit_28.
Axiom proof_of_search_best_sudoku_score_safety_wit_29 : search_best_sudoku_score_safety_wit_29.
Axiom proof_of_search_best_sudoku_score_safety_wit_30 : search_best_sudoku_score_safety_wit_30.
Axiom proof_of_search_best_sudoku_score_safety_wit_31 : search_best_sudoku_score_safety_wit_31.
Axiom proof_of_search_best_sudoku_score_safety_wit_32 : search_best_sudoku_score_safety_wit_32.
Axiom proof_of_search_best_sudoku_score_safety_wit_33 : search_best_sudoku_score_safety_wit_33.
Axiom proof_of_search_best_sudoku_score_safety_wit_34 : search_best_sudoku_score_safety_wit_34.
Axiom proof_of_search_best_sudoku_score_safety_wit_35 : search_best_sudoku_score_safety_wit_35.
Axiom proof_of_search_best_sudoku_score_safety_wit_36 : search_best_sudoku_score_safety_wit_36.
Axiom proof_of_search_best_sudoku_score_safety_wit_37 : search_best_sudoku_score_safety_wit_37.
Axiom proof_of_search_best_sudoku_score_safety_wit_38 : search_best_sudoku_score_safety_wit_38.
Axiom proof_of_search_best_sudoku_score_safety_wit_39 : search_best_sudoku_score_safety_wit_39.
Axiom proof_of_search_best_sudoku_score_safety_wit_40 : search_best_sudoku_score_safety_wit_40.
Axiom proof_of_search_best_sudoku_score_safety_wit_41 : search_best_sudoku_score_safety_wit_41.
Axiom proof_of_search_best_sudoku_score_safety_wit_42 : search_best_sudoku_score_safety_wit_42.
Axiom proof_of_search_best_sudoku_score_safety_wit_43 : search_best_sudoku_score_safety_wit_43.
Axiom proof_of_search_best_sudoku_score_safety_wit_44 : search_best_sudoku_score_safety_wit_44.
Axiom proof_of_search_best_sudoku_score_safety_wit_45 : search_best_sudoku_score_safety_wit_45.
Axiom proof_of_search_best_sudoku_score_safety_wit_46 : search_best_sudoku_score_safety_wit_46.
Axiom proof_of_search_best_sudoku_score_safety_wit_47 : search_best_sudoku_score_safety_wit_47.
Axiom proof_of_search_best_sudoku_score_safety_wit_48 : search_best_sudoku_score_safety_wit_48.
Axiom proof_of_search_best_sudoku_score_safety_wit_49 : search_best_sudoku_score_safety_wit_49.
Axiom proof_of_search_best_sudoku_score_safety_wit_50 : search_best_sudoku_score_safety_wit_50.
Axiom proof_of_search_best_sudoku_score_safety_wit_51 : search_best_sudoku_score_safety_wit_51.
Axiom proof_of_search_best_sudoku_score_safety_wit_52 : search_best_sudoku_score_safety_wit_52.
Axiom proof_of_search_best_sudoku_score_safety_wit_53 : search_best_sudoku_score_safety_wit_53.
Axiom proof_of_search_best_sudoku_score_safety_wit_54 : search_best_sudoku_score_safety_wit_54.
Axiom proof_of_search_best_sudoku_score_safety_wit_55 : search_best_sudoku_score_safety_wit_55.
Axiom proof_of_search_best_sudoku_score_safety_wit_56 : search_best_sudoku_score_safety_wit_56.
Axiom proof_of_search_best_sudoku_score_safety_wit_57 : search_best_sudoku_score_safety_wit_57.
Axiom proof_of_search_best_sudoku_score_safety_wit_58 : search_best_sudoku_score_safety_wit_58.
Axiom proof_of_search_best_sudoku_score_safety_wit_59 : search_best_sudoku_score_safety_wit_59.
Axiom proof_of_search_best_sudoku_score_safety_wit_60 : search_best_sudoku_score_safety_wit_60.
Axiom proof_of_search_best_sudoku_score_safety_wit_61 : search_best_sudoku_score_safety_wit_61.
Axiom proof_of_search_best_sudoku_score_safety_wit_62 : search_best_sudoku_score_safety_wit_62.
Axiom proof_of_search_best_sudoku_score_safety_wit_63 : search_best_sudoku_score_safety_wit_63.
Axiom proof_of_search_best_sudoku_score_safety_wit_64 : search_best_sudoku_score_safety_wit_64.
Axiom proof_of_search_best_sudoku_score_safety_wit_65 : search_best_sudoku_score_safety_wit_65.
Axiom proof_of_search_best_sudoku_score_safety_wit_66 : search_best_sudoku_score_safety_wit_66.
Axiom proof_of_search_best_sudoku_score_safety_wit_67 : search_best_sudoku_score_safety_wit_67.
Axiom proof_of_search_best_sudoku_score_safety_wit_68 : search_best_sudoku_score_safety_wit_68.
Axiom proof_of_search_best_sudoku_score_safety_wit_69 : search_best_sudoku_score_safety_wit_69.
Axiom proof_of_search_best_sudoku_score_safety_wit_70 : search_best_sudoku_score_safety_wit_70.
Axiom proof_of_search_best_sudoku_score_safety_wit_71 : search_best_sudoku_score_safety_wit_71.
Axiom proof_of_search_best_sudoku_score_safety_wit_72 : search_best_sudoku_score_safety_wit_72.
Axiom proof_of_search_best_sudoku_score_safety_wit_73 : search_best_sudoku_score_safety_wit_73.
Axiom proof_of_search_best_sudoku_score_safety_wit_74 : search_best_sudoku_score_safety_wit_74.
Axiom proof_of_search_best_sudoku_score_safety_wit_75 : search_best_sudoku_score_safety_wit_75.
Axiom proof_of_search_best_sudoku_score_safety_wit_76 : search_best_sudoku_score_safety_wit_76.
Axiom proof_of_search_best_sudoku_score_safety_wit_77 : search_best_sudoku_score_safety_wit_77.
Axiom proof_of_search_best_sudoku_score_safety_wit_78 : search_best_sudoku_score_safety_wit_78.
Axiom proof_of_search_best_sudoku_score_safety_wit_79 : search_best_sudoku_score_safety_wit_79.
Axiom proof_of_search_best_sudoku_score_safety_wit_80 : search_best_sudoku_score_safety_wit_80.
Axiom proof_of_search_best_sudoku_score_safety_wit_81 : search_best_sudoku_score_safety_wit_81.
Axiom proof_of_search_best_sudoku_score_safety_wit_82 : search_best_sudoku_score_safety_wit_82.
Axiom proof_of_search_best_sudoku_score_safety_wit_83 : search_best_sudoku_score_safety_wit_83.
Axiom proof_of_search_best_sudoku_score_safety_wit_84 : search_best_sudoku_score_safety_wit_84.
Axiom proof_of_search_best_sudoku_score_safety_wit_85 : search_best_sudoku_score_safety_wit_85.
Axiom proof_of_search_best_sudoku_score_safety_wit_86 : search_best_sudoku_score_safety_wit_86.
Axiom proof_of_search_best_sudoku_score_safety_wit_87 : search_best_sudoku_score_safety_wit_87.
Axiom proof_of_search_best_sudoku_score_safety_wit_88 : search_best_sudoku_score_safety_wit_88.
Axiom proof_of_search_best_sudoku_score_safety_wit_89 : search_best_sudoku_score_safety_wit_89.
Axiom proof_of_search_best_sudoku_score_safety_wit_90 : search_best_sudoku_score_safety_wit_90.
Axiom proof_of_search_best_sudoku_score_safety_wit_91 : search_best_sudoku_score_safety_wit_91.
Axiom proof_of_search_best_sudoku_score_safety_wit_92 : search_best_sudoku_score_safety_wit_92.
Axiom proof_of_search_best_sudoku_score_safety_wit_93 : search_best_sudoku_score_safety_wit_93.
Axiom proof_of_search_best_sudoku_score_safety_wit_94 : search_best_sudoku_score_safety_wit_94.
Axiom proof_of_search_best_sudoku_score_safety_wit_95 : search_best_sudoku_score_safety_wit_95.
Axiom proof_of_search_best_sudoku_score_safety_wit_96 : search_best_sudoku_score_safety_wit_96.
Axiom proof_of_search_best_sudoku_score_safety_wit_97 : search_best_sudoku_score_safety_wit_97.
Axiom proof_of_search_best_sudoku_score_safety_wit_98 : search_best_sudoku_score_safety_wit_98.
Axiom proof_of_search_best_sudoku_score_safety_wit_99 : search_best_sudoku_score_safety_wit_99.
Axiom proof_of_search_best_sudoku_score_safety_wit_100 : search_best_sudoku_score_safety_wit_100.
Axiom proof_of_search_best_sudoku_score_safety_wit_101 : search_best_sudoku_score_safety_wit_101.
Axiom proof_of_search_best_sudoku_score_safety_wit_102 : search_best_sudoku_score_safety_wit_102.
Axiom proof_of_search_best_sudoku_score_safety_wit_103 : search_best_sudoku_score_safety_wit_103.
Axiom proof_of_search_best_sudoku_score_safety_wit_104 : search_best_sudoku_score_safety_wit_104.
Axiom proof_of_search_best_sudoku_score_safety_wit_105 : search_best_sudoku_score_safety_wit_105.
Axiom proof_of_search_best_sudoku_score_safety_wit_106 : search_best_sudoku_score_safety_wit_106.
Axiom proof_of_search_best_sudoku_score_safety_wit_107 : search_best_sudoku_score_safety_wit_107.
Axiom proof_of_search_best_sudoku_score_safety_wit_108 : search_best_sudoku_score_safety_wit_108.
Axiom proof_of_search_best_sudoku_score_safety_wit_109 : search_best_sudoku_score_safety_wit_109.
Axiom proof_of_search_best_sudoku_score_safety_wit_110 : search_best_sudoku_score_safety_wit_110.
Axiom proof_of_search_best_sudoku_score_entail_wit_1 : search_best_sudoku_score_entail_wit_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_2 : search_best_sudoku_score_entail_wit_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_3 : search_best_sudoku_score_entail_wit_3.
Axiom proof_of_search_best_sudoku_score_entail_wit_4_1 : search_best_sudoku_score_entail_wit_4_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_4_2 : search_best_sudoku_score_entail_wit_4_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_5_1 : search_best_sudoku_score_entail_wit_5_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_5_2 : search_best_sudoku_score_entail_wit_5_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_6_1 : search_best_sudoku_score_entail_wit_6_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_6_2 : search_best_sudoku_score_entail_wit_6_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_7_1 : search_best_sudoku_score_entail_wit_7_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_7_2 : search_best_sudoku_score_entail_wit_7_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_7_3 : search_best_sudoku_score_entail_wit_7_3.
Axiom proof_of_search_best_sudoku_score_entail_wit_8 : search_best_sudoku_score_entail_wit_8.
Axiom proof_of_search_best_sudoku_score_entail_wit_9 : search_best_sudoku_score_entail_wit_9.
Axiom proof_of_search_best_sudoku_score_entail_wit_10 : search_best_sudoku_score_entail_wit_10.
Axiom proof_of_search_best_sudoku_score_entail_wit_11_1 : search_best_sudoku_score_entail_wit_11_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_11_2 : search_best_sudoku_score_entail_wit_11_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_11_3 : search_best_sudoku_score_entail_wit_11_3.
Axiom proof_of_search_best_sudoku_score_entail_wit_11_4 : search_best_sudoku_score_entail_wit_11_4.
Axiom proof_of_search_best_sudoku_score_entail_wit_11_5 : search_best_sudoku_score_entail_wit_11_5.
Axiom proof_of_search_best_sudoku_score_entail_wit_11_6 : search_best_sudoku_score_entail_wit_11_6.
Axiom proof_of_search_best_sudoku_score_entail_wit_12 : search_best_sudoku_score_entail_wit_12.
Axiom proof_of_search_best_sudoku_score_entail_wit_13 : search_best_sudoku_score_entail_wit_13.
Axiom proof_of_search_best_sudoku_score_entail_wit_14_1 : search_best_sudoku_score_entail_wit_14_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_14_2 : search_best_sudoku_score_entail_wit_14_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_15_1 : search_best_sudoku_score_entail_wit_15_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_15_2 : search_best_sudoku_score_entail_wit_15_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_16_1 : search_best_sudoku_score_entail_wit_16_1.
Axiom proof_of_search_best_sudoku_score_entail_wit_16_2 : search_best_sudoku_score_entail_wit_16_2.
Axiom proof_of_search_best_sudoku_score_entail_wit_16_3 : search_best_sudoku_score_entail_wit_16_3.
Axiom proof_of_search_best_sudoku_score_return_wit_1 : search_best_sudoku_score_return_wit_1.
Axiom proof_of_search_best_sudoku_score_return_wit_2 : search_best_sudoku_score_return_wit_2.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_1 : search_best_sudoku_score_partial_solve_wit_1.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_2_pure : search_best_sudoku_score_partial_solve_wit_2_pure.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_2 : search_best_sudoku_score_partial_solve_wit_2.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_3 : search_best_sudoku_score_partial_solve_wit_3.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_4 : search_best_sudoku_score_partial_solve_wit_4.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_5 : search_best_sudoku_score_partial_solve_wit_5.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_6 : search_best_sudoku_score_partial_solve_wit_6.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_7 : search_best_sudoku_score_partial_solve_wit_7.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_8 : search_best_sudoku_score_partial_solve_wit_8.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_9_pure : search_best_sudoku_score_partial_solve_wit_9_pure.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_9 : search_best_sudoku_score_partial_solve_wit_9.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_10 : search_best_sudoku_score_partial_solve_wit_10.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_11_pure : search_best_sudoku_score_partial_solve_wit_11_pure.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_11 : search_best_sudoku_score_partial_solve_wit_11.
Axiom proof_of_search_best_sudoku_score_partial_solve_wit_12 : search_best_sudoku_score_partial_solve_wit_12.
Axiom proof_of_solve_target_sudoku_safety_wit_1 : solve_target_sudoku_safety_wit_1.
Axiom proof_of_solve_target_sudoku_safety_wit_2 : solve_target_sudoku_safety_wit_2.
Axiom proof_of_solve_target_sudoku_safety_wit_3 : solve_target_sudoku_safety_wit_3.
Axiom proof_of_solve_target_sudoku_safety_wit_4 : solve_target_sudoku_safety_wit_4.
Axiom proof_of_solve_target_sudoku_safety_wit_5 : solve_target_sudoku_safety_wit_5.
Axiom proof_of_solve_target_sudoku_safety_wit_6 : solve_target_sudoku_safety_wit_6.
Axiom proof_of_solve_target_sudoku_safety_wit_7 : solve_target_sudoku_safety_wit_7.
Axiom proof_of_solve_target_sudoku_safety_wit_8 : solve_target_sudoku_safety_wit_8.
Axiom proof_of_solve_target_sudoku_safety_wit_9 : solve_target_sudoku_safety_wit_9.
Axiom proof_of_solve_target_sudoku_safety_wit_10 : solve_target_sudoku_safety_wit_10.
Axiom proof_of_solve_target_sudoku_safety_wit_11 : solve_target_sudoku_safety_wit_11.
Axiom proof_of_solve_target_sudoku_safety_wit_12 : solve_target_sudoku_safety_wit_12.
Axiom proof_of_solve_target_sudoku_safety_wit_13 : solve_target_sudoku_safety_wit_13.
Axiom proof_of_solve_target_sudoku_safety_wit_14 : solve_target_sudoku_safety_wit_14.
Axiom proof_of_solve_target_sudoku_safety_wit_15 : solve_target_sudoku_safety_wit_15.
Axiom proof_of_solve_target_sudoku_safety_wit_16 : solve_target_sudoku_safety_wit_16.
Axiom proof_of_solve_target_sudoku_safety_wit_17 : solve_target_sudoku_safety_wit_17.
Axiom proof_of_solve_target_sudoku_safety_wit_18 : solve_target_sudoku_safety_wit_18.
Axiom proof_of_solve_target_sudoku_safety_wit_19 : solve_target_sudoku_safety_wit_19.
Axiom proof_of_solve_target_sudoku_entail_wit_1 : solve_target_sudoku_entail_wit_1.
Axiom proof_of_solve_target_sudoku_entail_wit_2 : solve_target_sudoku_entail_wit_2.
Axiom proof_of_solve_target_sudoku_entail_wit_3_1 : solve_target_sudoku_entail_wit_3_1.
Axiom proof_of_solve_target_sudoku_entail_wit_3_2 : solve_target_sudoku_entail_wit_3_2.
Axiom proof_of_solve_target_sudoku_entail_wit_4 : solve_target_sudoku_entail_wit_4.
Axiom proof_of_solve_target_sudoku_return_wit_1 : solve_target_sudoku_return_wit_1.
Axiom proof_of_solve_target_sudoku_return_wit_2 : solve_target_sudoku_return_wit_2.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_1 : solve_target_sudoku_partial_solve_wit_1.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_2 : solve_target_sudoku_partial_solve_wit_2.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_3_pure : solve_target_sudoku_partial_solve_wit_3_pure.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_3 : solve_target_sudoku_partial_solve_wit_3.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_4 : solve_target_sudoku_partial_solve_wit_4.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_5 : solve_target_sudoku_partial_solve_wit_5.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_6_pure : solve_target_sudoku_partial_solve_wit_6_pure.
Axiom proof_of_solve_target_sudoku_partial_solve_wit_6 : solve_target_sudoku_partial_solve_wit_6.

End VC_Correct.
