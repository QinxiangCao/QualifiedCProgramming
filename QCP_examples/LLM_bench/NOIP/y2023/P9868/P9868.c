#include "array2_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9868.p9868_lib */
/*@ Extern
    (LetterExtreme : Z -> list Z -> Z -> Z -> Prop)
    (DictionaryExtremaPrefix : list (list Z) -> Z -> list Z -> list Z -> Z -> Prop)
    (SmallerThanOtherMaxima : Z -> list Z -> Z -> Z -> Prop)
    (DictionaryWinnerPrefix : list (list Z) -> Z -> Z -> list Z -> Z -> Prop)
*/

/* Pick the least letter when find_maximum is zero, or the greatest
   letter when it is one. Words contain letter codes from 0 through 25. */
int word_extreme(int words[3000][3000], int row, int width, int find_maximum)
/*@ With (dictionary : list (list Z))
    Require 0 <= row && row < 3000 && 1 <= width && width <= 3000 &&
        0 <= find_maximum && find_maximum <= 1 &&
        IntArray2::full(words, 3000, 3000, dictionary)
    Ensure LetterExtreme(find_maximum, Znth(row, dictionary, nil), width, __return) &&
        IntArray2::full(words, 3000, 3000, dictionary)
*/
{
    int extreme = words[row][0];
    int column = 1;
    /*@ Inv Assert
        words == words@pre && row == row@pre && width == width@pre &&
        find_maximum == find_maximum@pre &&
        0 <= row && row < 3000 && 1 <= column && column <= width && width <= 3000 &&
        0 <= find_maximum && find_maximum <= 1 &&
        LetterExtreme(find_maximum, Znth(row, dictionary, nil), column, extreme) &&
        IntArray2::full(words, 3000, 3000, dictionary)
    */
    while (column < width) {
        int letter = words[row][column];
        if (find_maximum == 0) {
            if (letter < extreme) {
                extreme = letter;
            }
        } else {
            if (letter > extreme) {
                extreme = letter;
            }
        }
        column = column + 1;
    }
    return extreme;
}

void dictionary_winners(int count, int width, int words[3000][3000],
                        int *minimum_letters, int *maximum_letters, int *winners)
/*@ With (dictionary : list (list Z)) (initial_minimums initial_maximums initial_winners : list Z)
    Require 1 <= count && count <= 3000 && 1 <= width && width <= 3000 &&
        IntArray2::full(words, 3000, 3000, dictionary) *
        IntArray::full(minimum_letters, count, initial_minimums) *
        IntArray::full(maximum_letters, count, initial_maximums) *
        IntArray::full(winners, count, initial_winners)
    Ensure exists (minimums maximums flags : list Z),
        DictionaryWinnerPrefix(dictionary, count, width, flags, count) &&
        IntArray2::full(words, 3000, 3000, dictionary) *
        IntArray::full(minimum_letters, count, minimums) *
        IntArray::full(maximum_letters, count, maximums) *
        IntArray::full(winners, count, flags)
*/
{
    int row = 0;
    /*@ Inv Assert exists (minimums maximums : list Z),
        count == count@pre && width == width@pre && words == words@pre &&
        minimum_letters == minimum_letters@pre && maximum_letters == maximum_letters@pre &&
        winners == winners@pre &&
        0 <= row && row <= count && 1 <= count && count <= 3000 &&
        1 <= width && width <= 3000 &&
        DictionaryExtremaPrefix(dictionary, width, minimums, maximums, row) &&
        IntArray2::full(words, 3000, 3000, dictionary) *
        IntArray::full(minimum_letters, count, minimums) *
        IntArray::full(maximum_letters, count, maximums) *
        IntArray::full(winners, count, initial_winners)
    */
    while (row < count) {
        minimum_letters[row] = word_extreme(words, row, width, 0);
        maximum_letters[row] = word_extreme(words, row, width, 1);
        row = row + 1;
    }

    row = 0;
    /*@ Inv Assert exists (minimums maximums flags : list Z),
        count == count@pre && width == width@pre && words == words@pre &&
        minimum_letters == minimum_letters@pre && maximum_letters == maximum_letters@pre &&
        winners == winners@pre &&
        0 <= row && row <= count && 1 <= count && count <= 3000 &&
        1 <= width && width <= 3000 &&
        DictionaryExtremaPrefix(dictionary, width, minimums, maximums, count) &&
        DictionaryWinnerPrefix(dictionary, count, width, flags, row) &&
        IntArray2::full(words, 3000, 3000, dictionary) *
        IntArray::full(minimum_letters, count, minimums) *
        IntArray::full(maximum_letters, count, maximums) *
        IntArray::full(winners, count, flags)
    */
    while (row < count) {
        int can_win = 1;
        int candidate_minimum = minimum_letters[row];
        int other = 0;
        /*@ Inv Assert exists (minimums maximums flags : list Z),
            count == count@pre && width == width@pre && words == words@pre &&
            minimum_letters == minimum_letters@pre && maximum_letters == maximum_letters@pre &&
            winners == winners@pre &&
            0 <= row && row < count && 1 <= count && count <= 3000 &&
            0 <= other && other <= count && 1 <= width && width <= 3000 &&
            candidate_minimum == Znth(row, minimums, 0) &&
            ((can_win == 1 && SmallerThanOtherMaxima(candidate_minimum, maximums, row, other)) ||
                (can_win == 0 && ! SmallerThanOtherMaxima(candidate_minimum, maximums, row, other))) &&
            DictionaryExtremaPrefix(dictionary, width, minimums, maximums, count) &&
            DictionaryWinnerPrefix(dictionary, count, width, flags, row) &&
            IntArray2::full(words, 3000, 3000, dictionary) *
            IntArray::full(minimum_letters, count, minimums) *
            IntArray::full(maximum_letters, count, maximums) *
            IntArray::full(winners, count, flags)
        */
        while (other < count) {
            if (other != row) {
                if (candidate_minimum >= maximum_letters[other]) {
                    can_win = 0;
                }
            }
            other = other + 1;
        }
        winners[row] = can_win;
        row = row + 1;
    }
}
