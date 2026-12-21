/* NOIP 2008 Senior P1125; inputs are ASCII lowercase letters. */
/*@ Extern
      (LetterCount : list Z -> Z -> Z)
      (MonkeyPrime : Z -> Prop)
      (LuckyWordSpec : list Z -> Z -> Prop)
      (FrequencyExtrema : list Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1125.monkey_lib */
/* Logical declarations end here; C signatures follow. */
int is_prime_small(int x)
/*@ Require 0 <= x && x <= 99
    Ensure (__return == 1 && MonkeyPrime(x)) ||
           (__return == 0 && !MonkeyPrime(x))
 */
{
    if (x < 2) return 0;
    int d = 2;
    /*@ Inv Assert
        x == x@pre && 2 <= x && x <= 99 &&
        2 <= d && d <= x &&
        (forall (q : Z) (k : Z), (2 <= q && q < d) => x != k * q)
     */
    while (d < x) {
        if (x % d == 0) return 0;
        d = d + 1;
    }
    return 1;
}

int lucky_word(int n, int *letters, int *freq)
/*@ With (word : list Z)
    Require 1 <= n && n <= 99 && Zlength(word) == n &&
      (forall (j : Z), (0 <= j && j < n) =>
        (97 <= Znth(j, word, 0) && Znth(j, word, 0) <= 122)) &&
      IntArray::full(letters, n, word) * IntArray::undef_full(freq, 26)
    Ensure exists counts,
      LuckyWordSpec(word, __return) &&
      IntArray::full(letters, n, word) * IntArray::full(freq, 26, counts)
 */
{
    int i = 0;
    /*@ Inv Assert exists written,
        n == n@pre && letters == letters@pre && freq == freq@pre &&
        1 <= n && n <= 99 && Zlength(word) == n &&
        (forall (j : Z), (0 <= j && j < n) =>
          (97 <= Znth(j, word, 0) && Znth(j, word, 0) <= 122)) &&
        0 <= i && i <= 26 && Zlength(written) == i &&
        (forall (j : Z), (0 <= j && j < i) => Znth(j, written, 0) == 0) &&
        IntArray::full(letters, n, word) *
        IntArray::seg(freq, 0, i, written) * IntArray::undef_seg(freq, i, 26)
     */
    while (i < 26) {
        freq[i] = 0;
        i = i + 1;
    }
    i = 0;
    /*@ Inv Assert exists counts,
        n == n@pre && letters == letters@pre && freq == freq@pre &&
        1 <= n && n <= 99 && Zlength(word) == n && Zlength(counts) == 26 &&
        (forall (j : Z), (0 <= j && j < n) =>
          (97 <= Znth(j, word, 0) && Znth(j, word, 0) <= 122)) &&
        0 <= i && i <= n &&
        (forall (j : Z), (0 <= j && j < 26) =>
          (Znth(j, counts, 0) == LetterCount(sublist(0, i, word), j + 97) &&
           0 <= Znth(j, counts, 0) && Znth(j, counts, 0) <= i)) &&
        IntArray::full(letters, n, word) * IntArray::full(freq, 26, counts)
     */
    while (i < n) {
        int c = letters[i] - 97;
        /*@ Assert exists counts,
            n == n@pre && letters == letters@pre && freq == freq@pre &&
            1 <= n && n <= 99 && Zlength(word) == n && Zlength(counts) == 26 &&
            (forall (j : Z), (0 <= j && j < n) =>
              (97 <= Znth(j, word, 0) && Znth(j, word, 0) <= 122)) &&
            0 <= i && i < n &&
            c == Znth(i, word, 0) - 97 && 0 <= c && c < 26 &&
            0 <= Znth(c, counts, 0) && Znth(c, counts, 0) <= i &&
            (forall (j : Z), (0 <= j && j < 26) =>
              (Znth(j, counts, 0) == LetterCount(sublist(0, i, word), j + 97) &&
               0 <= Znth(j, counts, 0) && Znth(j, counts, 0) <= i)) &&
            IntArray::full(letters, n, word) * IntArray::full(freq, 26, counts)
         */
        freq[c] = freq[c] + 1;
        i = i + 1;
    }
    int maximum = 0;
    int minimum = 100;
    i = 0;
    /*@ Inv Assert exists counts,
        n == n@pre && letters == letters@pre && freq == freq@pre &&
        1 <= n && n <= 99 && Zlength(word) == n && Zlength(counts) == 26 &&
        (forall (j : Z), (0 <= j && j < n) =>
          (97 <= Znth(j, word, 0) && Znth(j, word, 0) <= 122)) &&
        (forall (j : Z), (0 <= j && j < 26) =>
          (Znth(j, counts, 0) == LetterCount(word, j + 97) &&
           0 <= Znth(j, counts, 0) && Znth(j, counts, 0) <= n)) &&
        0 <= i && i <= 26 && 0 <= maximum && maximum <= n &&
        1 <= minimum && minimum <= 100 &&
        FrequencyExtrema(counts, i, maximum, minimum) &&
        IntArray::full(letters, n, word) * IntArray::full(freq, 26, counts)
     */
    while (i < 26) {
        int count = freq[i];
        if (count > 0) {
            if (count > maximum) maximum = count;
            if (count < minimum) minimum = count;
        }
        i = i + 1;
    }
    int difference = maximum - minimum;
    if (is_prime_small(difference)) return difference;
    return 0;
}
