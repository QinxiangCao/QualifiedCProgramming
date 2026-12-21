#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"
#include "../../../../verification/int_array_def.h"
/*@ Extern (Letters : list Z -> Prop)
               (VigenerePlaintext : list Z -> list Z -> list Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1079.vigenere_cipher_lib */

void vigenere_decrypt(int key_len, int n, int *key, int *cipher, int *plain)
/*@ With (ks : list Z) (cs : list Z)
    Require 1 <= key_len && key_len <= 100 && 1 <= n && n <= 1000 &&
      Zlength(ks) == key_len && Zlength(cs) == n &&
      Letters(ks) && Letters(cs) &&
      IntArray::full(key, key_len, ks) *
      IntArray::full(cipher, n, cs) * IntArray::undef_full(plain, n)
    Ensure exists ps, VigenerePlaintext(ks, cs, ps) &&
      IntArray::full(key, key_len, ks) *
      IntArray::full(cipher, n, cs) * IntArray::full(plain, n, ps)
 */
{
    int i = 0;
    /*@ Inv Assert exists ps,
      key_len == key_len@pre && n == n@pre && key == key@pre &&
      cipher == cipher@pre && plain == plain@pre &&
      1 <= key_len && key_len <= 100 && 1 <= n && n <= 1000 &&
      0 <= i && i <= n && Zlength(ks) == key_len && Zlength(cs) == n && Zlength(ps) == i &&
      0 <= i % key_len && i % key_len < key_len &&
      Letters(ks) && Letters(cs) &&
      VigenerePlaintext(ks, sublist(0, i, cs), ps) &&
      IntArray::full(key, key_len, ks) * IntArray::full(cipher, n, cs) *
      IntArray::seg(plain, 0, i, ps) * IntArray::undef_seg(plain, i, n)
     */
    while (i < n) {
        int kc = key[i % key_len];
        int shift;
        if (kc >= 97) {
            shift = kc - 97;
        } else {
            shift = kc - 65;
        }
        int cc = cipher[i];
        int base;
        if (cc >= 97) {
            base = 97;
        } else {
            base = 65;
        }
        plain[i] = (cc - base - shift + 26) % 26 + base;
        i = i + 1;
    }
}
