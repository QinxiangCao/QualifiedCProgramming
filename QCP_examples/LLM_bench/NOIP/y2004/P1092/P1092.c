#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1092.P1092_lib */
/*@ Extern
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (eq : {A} -> A -> A -> Prop)
      (Z::le : Z -> Z -> Prop)
      (Z::ge : Z -> Z -> Prop)
      (AlphameticAnswer : Z -> list (list Z) -> Z -> list Z -> Prop)
      (AlphameticSolution : Z -> list (list Z) -> list Z -> Prop)
      (AlphameticAllLetters : Z -> list (list Z) -> Prop)
      (AlphameticUsed : Z -> list Z -> list Z -> Prop)
      (AlphameticCandidate : Z -> list (list Z) -> list Z -> list Z -> Prop)
      (AlphameticProgress : Z -> list (list Z) -> Z -> Z -> Z -> list Z -> Prop)
 */

static int solve_column(int n, const int letters[3][26], int column,
                        int carry, int digits[26], int used[26])
/*@ column_contract <= implementation
    With (board : list (list Z)) (partial : list Z) (flags : list Z)
    Require 1 <= n && n <= 26 && -1 <= column && column < n &&
      0 <= carry && carry <= 1 &&
      (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
      Forall(Z::le(-1), partial) && Forall(Z::ge(n - 1), partial) &&
      AlphameticUsed(n, partial, flags) &&
      AlphameticProgress(n, board, column, 0, carry, partial) &&
      IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags)
    Ensure
      (__return == 1 && exists (final : list Z) (final_flags : list Z),
        AlphameticCandidate(n, board, partial, final) &&
        IntArray2::full(letters, 3, 26, board) *
        IntArray::full(digits, n, final) * IntArray::full(used, n, final_flags)) ||
      (__return == 0 &&
        (forall (candidate : list Z), !AlphameticCandidate(n, board, partial, candidate)) &&
        IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags))
 */
;

static int assign_addend(int n, const int letters[3][26], int column,
                         int carry, int row, int digits[26], int used[26])
/*@ With (board : list (list Z)) (partial : list Z) (flags : list Z)
    Require 1 <= n && n <= 26 && 0 <= column && column < n &&
      0 <= carry && carry <= 1 && 0 <= row && row <= 2 &&
      (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
      Forall(Z::le(-1), partial) && Forall(Z::ge(n - 1), partial) &&
      AlphameticUsed(n, partial, flags) &&
      AlphameticProgress(n, board, column, row, carry, partial) &&
      IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags)
    Ensure
      (__return == 1 && exists (final : list Z) (final_flags : list Z),
        AlphameticCandidate(n, board, partial, final) &&
        IntArray2::full(letters, 3, 26, board) *
        IntArray::full(digits, n, final) * IntArray::full(used, n, final_flags)) ||
      (__return == 0 &&
        (forall (candidate : list Z), !AlphameticCandidate(n, board, partial, candidate)) &&
        IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags))
 */
{
    if (row < 2) {
        int letter = letters[row][column];
        /*@ Assert n == n@pre && letters == letters@pre && column == column@pre &&
      carry == carry@pre && row == row@pre && digits == digits@pre && used == used@pre &&
      1 <= n && n <= 26 && 0 <= column && column < n &&
      0 <= carry && carry <= 1 && 0 <= row && row < 2 && 0 <= letter && letter < n && letter == board[row][column] &&
      (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
      Forall(Z::le(-1), partial) && Forall(Z::ge(n - 1), partial) &&
      AlphameticUsed(n, partial, flags) &&
      AlphameticProgress(n, board, column, row, carry, partial) &&
      IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags) */
        if (digits[letter] >= 0) {
            return assign_addend(n, letters, column, carry, row + 1, digits, used);
        }
        /*@ Inv Assert
            n == n@pre && letters == letters@pre && column == column@pre &&
            carry == carry@pre && row == row@pre &&
            digits == digits@pre && used == used@pre &&
            1 <= n && n <= 26 && 0 <= column && column < n &&
            0 <= carry && carry <= 1 && 0 <= row && row < 2 &&
            0 <= letter && letter < n && letter == board[row][column] &&
            -1 <= digit && digit < n && Znth(letter, partial, -1) == -1 &&
            (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
            Forall(Z::le(-1), partial) && Forall(Z::ge(n - 1), partial) &&
            AlphameticUsed(n, partial, flags) &&
            AlphameticProgress(n, board, column, row, carry, partial) &&
            (forall (candidate : list Z), (AlphameticCandidate(n, board, partial, candidate)) =>
              (Znth(letter, candidate, -1) <= digit)) &&
            IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags)
         */
        for (int digit = n - 1; digit >= 0; --digit) {
            if (used[digit] == 0) {
                digits[letter] = digit;
                used[digit] = 1;
                if (assign_addend(n, letters, column, carry, row + 1, digits, used)) {
                    return 1;
                }
                used[digit] = 0;
                digits[letter] = -1;
            }
        }
        return 0;
    }

    /*@ Assert row == 2 &&
      0 <= board[0][column] && board[0][column] < n &&
      0 <= board[1][column] && board[1][column] < n &&
      0 <= board[2][column] && board[2][column] < n &&
      0 <= Znth(board[0][column], partial, -1) &&
      Znth(board[0][column], partial, -1) < n &&
      0 <= Znth(board[1][column], partial, -1) &&
      Znth(board[1][column], partial, -1) < n &&
      n == n@pre && letters == letters@pre && column == column@pre &&
      carry == carry@pre && row == row@pre && digits == digits@pre && used == used@pre &&
      1 <= n && n <= 26 && 0 <= column && column < n &&
      0 <= carry && carry <= 1 && 0 <= row && row <= 2 &&
      (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
      Forall(Z::le(-1), partial) && Forall(Z::ge(n - 1), partial) &&
      AlphameticUsed(n, partial, flags) &&
      AlphameticProgress(n, board, column, row, carry, partial) &&
      IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags) */
    int sum = digits[letters[0][column]] + digits[letters[1][column]] + carry;
    int letter = letters[2][column];
    int digit = sum % n;
    int next_carry = sum / n;
    if (digits[letter] >= 0) {
        if (digits[letter] != digit) {
            return 0;
        }
        return solve_column(n, letters, column - 1, next_carry, digits, used);
    }
    /*@ Assert row == 2 &&
      0 <= board[0][column] && board[0][column] < n &&
      0 <= board[1][column] && board[1][column] < n &&
      0 <= board[2][column] && board[2][column] < n &&
      0 <= Znth(board[0][column], partial, -1) &&
      Znth(board[0][column], partial, -1) < n &&
      0 <= Znth(board[1][column], partial, -1) &&
      Znth(board[1][column], partial, -1) < n &&
      row == 2 && letter == board[2][column] && 0 <= letter && letter < n &&
      Znth(letter, partial, -1) == -1 &&
      sum == Znth(board[0][column], partial, -1) +
             Znth(board[1][column], partial, -1) + carry &&
      next_carry == sum / n && 0 <= next_carry && next_carry <= 1 &&
      digit == sum % n && 0 <= digit && digit < n &&
      n == n@pre && letters == letters@pre && column == column@pre &&
      carry == carry@pre && row == row@pre && digits == digits@pre && used == used@pre &&
      1 <= n && n <= 26 && 0 <= column && column < n &&
      0 <= carry && carry <= 1 && 0 <= row && row <= 2 &&
      (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
      Forall(Z::le(-1), partial) && Forall(Z::ge(n - 1), partial) &&
      AlphameticUsed(n, partial, flags) &&
      AlphameticProgress(n, board, column, row, carry, partial) &&
      IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags) */
    if (used[digit]) {
        return 0;
    }
    digits[letter] = digit;
    used[digit] = 1;
    if (solve_column(n, letters, column - 1, next_carry, digits, used)) {
        return 1;
    }
    used[digit] = 0;
    digits[letter] = -1;
    return 0;
}

static int solve_column(int n, const int letters[3][26], int column,
                        int carry, int digits[26], int used[26])
/*@ implementation
    With (board : list (list Z)) (partial : list Z) (flags : list Z)
    Require 1 <= n && n <= 26 && -1 <= column && column < n &&
      0 <= carry && carry <= 1 &&
      (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
      Forall(Z::le(-1), partial) && Forall(Z::ge(n - 1), partial) &&
      AlphameticUsed(n, partial, flags) &&
      AlphameticProgress(n, board, column, 0, carry, partial) &&
      IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags)
    Ensure
      (__return == 1 && exists (final : list Z) (final_flags : list Z),
        AlphameticCandidate(n, board, partial, final) &&
        IntArray2::full(letters, 3, 26, board) *
        IntArray::full(digits, n, final) * IntArray::full(used, n, final_flags)) ||
      (__return == 0 &&
        (forall (candidate : list Z), !AlphameticCandidate(n, board, partial, candidate)) &&
        IntArray2::full(letters, 3, 26, board) *
      IntArray::full(digits, n, partial) * IntArray::full(used, n, flags))
 */
{
    if (column < 0) {
        return carry == 0;
    }
    return assign_addend(n, letters, column, carry, 0, digits, used);
}

int solve_alphametic(int n, const int letters[3][26], int digits[26])
/*@ With (board : list (list Z))
    Require 1 <= n && n <= 26 && (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) &&
      AlphameticAllLetters(n, board) &&
      (exists (unique : list Z), AlphameticSolution(n, board, unique) &&
        (forall (other : list Z), AlphameticSolution(n, board, other) => other == unique)) &&
      IntArray2::full(letters, 3, 26, board) * IntArray::undef_full(digits, n)
    Ensure exists (final : list Z),
      AlphameticAnswer(n, board, __return, final) &&
      IntArray2::full(letters, 3, 26, board) * IntArray::full(digits, n, final)
 */

{
    int used[26];
    /*@ Inv Assert
        exists (partial : list Z) (flags : list Z),
        n == n@pre && letters == letters@pre && digits == digits@pre &&
        1 <= n && n <= 26 && 0 <= i && i <= n &&
        (forall (r : Z) (c : Z), (0 <= r && r < 3 && 0 <= c && c < n) =>
        (0 <= Znth(c, Znth(r, board, nil), 0) && Znth(c, Znth(r, board, nil), 0) < n)) && AlphameticAllLetters(n, board) &&
        (exists (unique : list Z), AlphameticSolution(n, board, unique) &&
          (forall (other : list Z), AlphameticSolution(n, board, other) => other == unique)) &&
        Forall(eq(-1), partial) && Forall(eq(0), flags) &&
        IntArray2::full(letters, 3, 26, board) *
        ((i < n &&
          IntArray::seg(digits, 0, i, partial) * IntArray::undef_seg(digits, i, n) *
          IntArray::seg(used, 0, i, flags) *
          IntArray::undef_seg(used, i, 26)) ||
         (i == n &&
          IntArray::full(digits, n, partial) *
          IntArray::full(pointer_offset(used, 0, int), n, flags) *
          IntArray::undef_seg(pointer_offset(used, 0, int), n, 26)))
     */
    for (int i = 0; i < n; ++i) {
        digits[i] = -1;
        used[i] = 0;
    }
    int result = solve_column(n, letters, n - 1, 0, digits, used);
    /*@ Assert exists (final : list Z),
        n == n@pre && letters == letters@pre && digits == digits@pre &&
        AlphameticAnswer(n, board, result, final) &&
        IntArray2::full(letters, 3, 26, board) *
        IntArray::full(digits, n, final) * IntArray::undef_full(used, 26)
     */
    return result;
}
