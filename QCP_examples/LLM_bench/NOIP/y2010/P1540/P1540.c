#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"

/*@ Extern
      (FIFOCache : Z -> list Z -> list Z)
      (FIFOLookups : Z -> list Z -> Z)
      (In : {A} -> A -> list A -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1540.translation_lib */
/* ; */

int machine_translation(int *words, int n, int capacity, int *history)
/*@ With (article : list Z)
    Require
      1 <= capacity && capacity <= 100 && 1 <= n && n <= 1000 &&
      (forall (i : Z), 0 <= i && i < n =>
        0 <= Znth(i, article, 0) && Znth(i, article, 0) <= 1000) &&
      IntArray::full(words, n, article) * IntArray::undef_full(history, n)
    Ensure
      exists inserted,
      __return == FIFOLookups(capacity, article) &&
      0 <= __return && __return <= n &&
      IntArray::full(words, n, article) *
      IntArray::seg(history, 0, __return, inserted) *
      IntArray::undef_seg(history, __return, n)
 */
{
    int head = 0;
    int tail = 0;
    int position = 0;
    /*@ Inv Assert
        exists inserted,
        words == words@pre && history == history@pre &&
        n == n@pre && capacity == capacity@pre &&
        1 <= n && n <= 1000 && 1 <= capacity && capacity <= 100 &&
        0 <= position && position <= n &&
        0 <= head && head <= tail && tail <= position &&
        tail - head <= capacity &&
        sublist(head, tail, inserted) == FIFOCache(capacity, sublist(0, position, article)) &&
        tail == FIFOLookups(capacity, sublist(0, position, article)) &&
        IntArray::full(words, n, article) *
        IntArray::seg(history, 0, tail, inserted) *
        IntArray::undef_seg(history, tail, n)
        by array_length
     */
    while (position < n) {
        int word = words[position];
        int found = 0;
        int scan = head;
        /*@ Inv Assert
            exists inserted,
            words == words@pre && history == history@pre &&
            n == n@pre && capacity == capacity@pre &&
            1 <= n && n <= 1000 && 1 <= capacity && capacity <= 100 &&
            0 <= position && position < n &&
            word == Znth(position, article, 0) &&
            0 <= head && head <= scan && scan <= tail && tail <= position &&
            tail - head <= capacity &&
            sublist(head, tail, inserted) == FIFOCache(capacity, sublist(0, position, article)) &&
            tail == FIFOLookups(capacity, sublist(0, position, article)) &&
            ((found == 0 && !In(word, sublist(head, scan, inserted))) ||
             (found == 1 && In(word, sublist(head, scan, inserted)))) &&
            IntArray::full(words, n, article) *
            IntArray::seg(history, 0, tail, inserted) *
            IntArray::undef_seg(history, tail, n)
            by array_length
         */
        while (scan < tail) {
            if (history[scan] == word) {
                found = 1;
            }
            scan = scan + 1;
        }
        if (found == 0) {
            if (tail - head == capacity) {
                head = head + 1;
            }
            history[tail] = word;
            tail = tail + 1;
        }
        position = position + 1;
    }
    return tail /*@ by array_length */;
}
