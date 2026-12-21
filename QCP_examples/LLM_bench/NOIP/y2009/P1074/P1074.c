#include "array2_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1074.p1074_lib */
/*@ Extern
(SudokuBoardShape : list (list Z) -> Prop)
(SudokuBoardWithDigitsOrBlanks : list (list Z) -> Prop)
(NonzeroDigitsRespectSudokuRules : list (list Z) -> Prop)
(DigitAbsentFromRowColumnAndBox : list (list Z) -> Z -> Z -> Z -> Prop)
(MaximumSudokuScore : list (list Z) -> Z -> Prop)
(BestCompletionScoreBelowDigit : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
(set_board_cell : list (list Z) -> Z -> Z -> Z -> list (list Z))
(board_cell : list (list Z) -> Z -> Z -> Z)
(BlankWithFewestLegalDigitsInPrefix : list (list Z) -> Z -> Z -> Z -> Z -> Z -> Prop)
(count_legal_digits_below : list (list Z) -> Z -> Z -> Z -> Z)
(score_of_scanned_cells : list (list Z) -> Z -> Z -> Z)
(ScannedCluesRespectSudokuRules : list (list Z) -> Z -> Z -> Prop)
(sudoku_score : list (list Z) -> Z)
*/
int can_place_digit(int board[9][9], int row, int col, int digit)
/*@ With (b : list (list Z))
Require SudokuBoardShape(b) &&
    (forall (board_row board_col : Z),
        (0 <= board_row && board_row < 9 && 0 <= board_col && board_col < 9) =>
        (0 <= board_cell(b, board_row, board_col) && board_cell(b, board_row, board_col) <= 9)) && 0 <= row && row < 9 && 0 <= col && col < 9 && 1 <= digit && digit <= 9 &&
    IntArray2::full(board, 9, 9, b)
Ensure ((__return == 1 && DigitAbsentFromRowColumnAndBox(b, row, col, digit)) || (__return == 0 && !DigitAbsentFromRowColumnAndBox(b, row, col, digit))) &&
    IntArray2::full(board, 9, 9, b)
*/
{
    int scan_index = 0;
    int box_column = 0;
    int box_top = row / 3 * 3;
    int box_left = col / 3 * 3;
    /*@ Inv Assert
        box_top == row/3*3 && box_left == col/3*3 && 0 <= box_top && box_top <= 6 &&
        0 <= box_left && box_left <= 6 &&
        box_column == box_column && board == board@pre && row == row@pre && col == col@pre &&
        digit == digit@pre &&
        SudokuBoardWithDigitsOrBlanks(b) && 0 <= row && row < 9 && 0 <= col && col < 9 &&
        1 <= digit && digit <= 9 && 0 <=
        scan_index && scan_index <= 9 && (forall (t:Z), (0 <= t && t < scan_index) =>
            (board_cell(b, row, t) != digit && board_cell(b, t, col) != digit)) &&
        IntArray2::full(board, 9, 9, b)
    */
    while (scan_index < 9) {
        if (board[row][scan_index] == digit || board[scan_index][col] == digit) {
            return 0;
        }
        scan_index++;
    }
    scan_index = box_top;
    /*@ Inv Assert
        box_top == row/3*3 && box_left == col/3*3 && 0 <= box_top && box_top <= 6 &&
        0 <= box_left && box_left <= 6 &&
        box_column == box_column && board == board@pre && row == row@pre && col == col@pre &&
        digit == digit@pre &&
        SudokuBoardWithDigitsOrBlanks(b) && 0 <= row && row < 9 && 0 <= col && col < 9 &&
        1 <= digit && digit <= 9 &&
        (forall (t:Z), (0 <= t && t < 9) => (board_cell(b, row, t) != digit
            && board_cell(b, t, col) != digit)) && box_top <= scan_index && scan_index <= box_top+3 &&
        (forall (s
            t:Z), (box_top <= s && s < scan_index && box_left <= t && t < box_left+3) =>
            board_cell(b, s, t) != digit) &&
        IntArray2::full(board, 9, 9, b)
    */
    while (scan_index < box_top + 3) {
        box_column = box_left;
        /*@ Inv Assert
            box_top == row/3*3 && box_left == col/3*3 && 0 <= box_top && box_top <= 6 &&
            0 <= box_left && box_left <= 6 &&
            box_column == box_column && board == board@pre && row == row@pre && col == col@pre &&
            digit == digit@pre &&
            SudokuBoardWithDigitsOrBlanks(b) && 0 <= row && row < 9 && 0 <= col && col < 9 &&
            1 <= digit && digit <= 9 &&
            box_top == row/3*3 && box_left == col/3*3 &&
            (forall (t:Z), (0 <= t && t < 9) => (board_cell(b, row, t) != digit
                && board_cell(b, t, col) != digit)) && box_top <= scan_index && scan_index < box_top+3 &&
            0 <= scan_index && scan_index < 9 && 0 <= box_column && box_column <= 9 &&
            box_left <= box_column && box_column <= box_left+3 &&
            (forall (t:Z), (box_left <= t && t < box_column) => board_cell(b, scan_index, t) != digit) &&
            (forall (s
                t:Z), (box_top <= s && s < scan_index && box_left <= t && t < box_left+3) =>
                board_cell(b, s, t) != digit) &&
            IntArray2::full(board, 9, 9, b)
        */
        while (box_column < box_left + 3) {
            if (board[scan_index][box_column] == digit) {
                return 0;
            }
            box_column++;
        }
        scan_index++;
    }
    return 1;
}
int search_best_sudoku_score(int board[9][9])
/*@ With (b : list (list Z))
Require SudokuBoardShape(b) &&
    (forall (board_row board_col : Z),
        (0 <= board_row && board_row < 9 && 0 <= board_col && board_col < 9) =>
        (0 <= board_cell(b, board_row, board_col) && board_cell(b, board_row, board_col) <= 9)) && NonzeroDigitsRespectSudokuRules(b) &&
    IntArray2::full(board, 9, 9, b)
Ensure MaximumSudokuScore(b, __return) &&
    IntArray2::full(board, 9, 9, b)
*/
{
    int row = -1;
    int col = -1;
    int fewest_candidates = 10;
    int scan_row = 0;
    int scan_column = 0;
    int candidate_digit = 0;
    int candidate_count = 0;
    int best_score = -1;
    int completion_score = 0;
    int total_score = 0;
    int edge_distance = 0;
    /* Search all blank cells and choose one with fewest legal digits. */
    /*@ Inv Assert
        row == row && col == col && fewest_candidates == fewest_candidates && scan_row == scan_row &&
        scan_column == scan_column && candidate_digit == candidate_digit &&
        candidate_count == candidate_count &&
        best_score == -1 && completion_score == completion_score && total_score == 0 &&
        edge_distance == edge_distance && board == board@pre && SudokuBoardWithDigitsOrBlanks(b) &&
        NonzeroDigitsRespectSudokuRules(b) &&
        0 <= scan_row && scan_row <= 9 &&
        BlankWithFewestLegalDigitsInPrefix(b, scan_row, 0, row, col, fewest_candidates)
        &&
        IntArray2::full(board, 9, 9, b)
    */
    while (scan_row < 9) {
        scan_column = 0;
        /*@ Inv Assert
            row == row && col == col && fewest_candidates == fewest_candidates && scan_row == scan_row &&
            scan_column == scan_column && candidate_digit == candidate_digit &&
            candidate_count == candidate_count &&
            best_score == -1 && completion_score == completion_score && total_score == 0 &&
            edge_distance == edge_distance && board == board@pre && SudokuBoardWithDigitsOrBlanks(b) &&
            NonzeroDigitsRespectSudokuRules(b) &&
            0 <= scan_row && scan_row < 9 && 0 <= scan_column && scan_column <= 9 &&
            BlankWithFewestLegalDigitsInPrefix(b, scan_row, scan_column, row, col, fewest_candidates) &&
            IntArray2::full(board, 9, 9, b)
        */
        while (scan_column < 9) {
            if (board[scan_row][scan_column] == 0) {
                candidate_count = 0;
                candidate_digit = 1;
                /*@ Inv Assert
                    row == row && col == col && fewest_candidates == fewest_candidates &&
                    scan_row == scan_row &&
                    scan_column == scan_column && candidate_digit == candidate_digit &&
                    candidate_count == candidate_count &&
                    best_score == -1 && completion_score == completion_score && total_score == 0 &&
                    edge_distance == edge_distance && board == board@pre &&
                    SudokuBoardWithDigitsOrBlanks(b) && NonzeroDigitsRespectSudokuRules(b) &&
                    0 <= scan_row && scan_row < 9 && 0 <= scan_column && scan_column < 9 &&
                    board_cell(b, scan_row, scan_column) == 0 &&
                    BlankWithFewestLegalDigitsInPrefix(b, scan_row, scan_column, row, col,
                        fewest_candidates) &&
                    1 <= candidate_digit && candidate_digit <= 10 &&
                    candidate_count == count_legal_digits_below(b, scan_row, scan_column,
                        candidate_digit) &&
                    IntArray2::full(board, 9, 9, b)
                */
                while (candidate_digit <= 9) {
                    if (can_place_digit(board, scan_row, scan_column, candidate_digit))
                        candidate_count++;
                    candidate_digit++;
                }
                if (candidate_count < fewest_candidates) {
                    fewest_candidates = candidate_count;
                    row = scan_row;
                    col = scan_column;
                }
            }
            scan_column++;
        }
        scan_row++;
    }
    if (row == -1) {
        scan_row = 0;
        /*@ Inv Assert
            row == row && col == col && fewest_candidates == fewest_candidates && scan_row == scan_row &&
            scan_column == scan_column && candidate_digit == candidate_digit &&
            candidate_count == candidate_count &&
            best_score == best_score && completion_score == completion_score &&
            total_score == total_score &&
            edge_distance == edge_distance && board == board@pre && SudokuBoardWithDigitsOrBlanks(b) &&
            NonzeroDigitsRespectSudokuRules(b) &&
            BlankWithFewestLegalDigitsInPrefix(b, 9, 0, -1, -1, 10) && 0 <= scan_row && scan_row <= 9 &&
            total_score == score_of_scanned_cells(b, scan_row, 0) &&
            IntArray2::full(board, 9, 9, b)
        */
        while (scan_row < 9) {
            scan_column = 0;
            /*@ Inv Assert
                row == row && col == col && fewest_candidates == fewest_candidates &&
                scan_row == scan_row &&
                scan_column == scan_column && candidate_digit == candidate_digit &&
                candidate_count == candidate_count &&
                best_score == best_score && completion_score == completion_score &&
                total_score == total_score &&
                edge_distance == edge_distance && board == board@pre &&
                SudokuBoardWithDigitsOrBlanks(b) && NonzeroDigitsRespectSudokuRules(b) &&
                BlankWithFewestLegalDigitsInPrefix(b, 9, 0, -1, -1, 10) &&
                0 <= scan_row && scan_row < 9 && 0 <= scan_column &&
                scan_column <= 9 && total_score == score_of_scanned_cells(b, scan_row, scan_column) &&
                IntArray2::full(board, 9, 9, b)
            */
            while (scan_column < 9) {
                edge_distance = scan_row;
                if (8 - scan_row < edge_distance)
                    edge_distance = 8 - scan_row;
                if (scan_column < edge_distance)
                    edge_distance = scan_column;
                if (8 - scan_column < edge_distance)
                    edge_distance = 8 - scan_column;
                total_score = total_score + board[scan_row][scan_column] * (6 + edge_distance);
                scan_column++;
            }
            scan_row++;
        }
        return total_score;
    }
    candidate_digit = 1;
    /*@ Inv Assert
        row == row && col == col && fewest_candidates == fewest_candidates && scan_row == scan_row &&
        scan_column == scan_column && candidate_digit == candidate_digit &&
        candidate_count == candidate_count &&
        best_score == best_score && completion_score == completion_score && total_score == total_score &&
        edge_distance == edge_distance && board == board@pre && SudokuBoardWithDigitsOrBlanks(b) &&
        NonzeroDigitsRespectSudokuRules(b) &&
        0 <= row && row < 9 && 0 <= col && col < 9 && board_cell(b, row, col) == 0 &&
        1 <= candidate_digit && candidate_digit <= 10 &&
        BestCompletionScoreBelowDigit(b, row, col, candidate_digit, best_score) &&
        IntArray2::full(board, 9, 9, b)
    */
    while (candidate_digit <= 9) {
        if (can_place_digit(board, row, col, candidate_digit)) {
            board[row][col] = candidate_digit;
            completion_score = search_best_sudoku_score(board);
            board[row][col] = 0;
            if (completion_score > best_score)
                best_score = completion_score;
        }
        candidate_digit++;
    }
    return best_score;
}
int solve_target_sudoku(int board[9][9])
/*@ With (b : list (list Z))
Require SudokuBoardShape(b) &&
    (forall (board_row board_col : Z),
        (0 <= board_row && board_row < 9 && 0 <= board_col && board_col < 9) =>
        (0 <= board_cell(b, board_row, board_col) && board_cell(b, board_row, board_col) <= 9)) &&
    IntArray2::full(board, 9, 9, b)
Ensure MaximumSudokuScore(b, __return) &&
    IntArray2::full(board, 9, 9, b)
*/
{
    int row = 0;
    int column = 0;
    int given_digit = 0;
    int digit_fits = 0;
    /*@ Inv Assert
        column == column && given_digit == given_digit && digit_fits == digit_fits &&
        board == board@pre &&
        SudokuBoardWithDigitsOrBlanks(b) && 0 <= row && row <= 9 &&
        ScannedCluesRespectSudokuRules(b, row, 0) &&
        IntArray2::full(board, 9, 9, b)
    */
    while (row < 9) {
        column = 0;
        /*@ Inv Assert
            column == column && given_digit == given_digit && digit_fits == digit_fits &&
            board == board@pre &&
            SudokuBoardWithDigitsOrBlanks(b) && 0 <= row && row < 9 && 0 <= column && column <= 9 &&
            ScannedCluesRespectSudokuRules(b, row, column) &&
            IntArray2::full(board, 9, 9, b)
        */
        while (column < 9) {
            given_digit = board[row][column];
            if (given_digit != 0) {
                board[row][column] = 0;
                digit_fits = can_place_digit(board, row, column, given_digit);
                board[row][column] = given_digit;
                if (!digit_fits) {
                    return -1;
                }
            }
            column++;
        }
        row++;
    }
    return search_best_sudoku_score(board);
}
#ifdef P1074_STANDALONE
#include <stdio.h>

int main(void) {
    int board[9][9];

    for (int row = 0; row < 9; ++row) {
        for (int column = 0; column < 9; ++column) {
            if (scanf("%d", &board[row][column]) != 1) {
                return 1;
            }
        }
    }
    printf("%d\n", solve_target_sudoku(board));
    return 0;
}
#endif
