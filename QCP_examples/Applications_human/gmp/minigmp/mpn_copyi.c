#include "gmp/minigmp/gmp_def.h"

void
mpn_copyi(unsigned int *d, unsigned int *s, int n)
/*@ shifted
  With l off
  Require
    n >= 0 && n + off <= INT_MAX && off >= 0 &&
    s == d + off * sizeof(unsigned int) &&
    Zlength(l) == n + off &&
    list_within_bound(UINT_MOD, l) &&
    UIntArray::full(d, n + off, l)
  Ensure
    UIntArray::seg(d, 0, n, sublist(off, off + n, l)) *
    UIntArray::seg(d, n, n + off, sublist(n, n + off, l))
*/
/*@ non_alias
  With val
  Require
    mpd_store_Z(UINT_MOD, s, val, n) *
    UIntArray::undef_full(d, n)
  Ensure
    mpd_store_Z(UINT_MOD, s, val, n) *
    mpd_store_Z(UINT_MOD, d, val, n)
*/
{
  /*@
    mpd_store_Z(UINT_MOD, s, val, n) $ (non_alias) non_alias
    which implies
    exists l,
      Zlength(l) == n &&
      list_to_Z(UINT_MOD, l) == val &&
      list_within_bound(UINT_MOD, l) &&
      UIntArray::full(s, n, l)
  */
  /*@ Given l $ (non_alias) non_alias */
  int i;
  /*@ Destruct $ (shifted) shifted with
        off_zero: off == 0;
        off_pos: off > 0
  */
  /*@ Assert
        d == d@pre &&
        s == s@pre &&
        n == n@pre &&
        off == 0 &&
        n >= 0 &&
        n + off <= INT_MAX &&
        s == d + off * sizeof(unsigned int) &&
        Zlength(l) == n + off &&
        list_within_bound(UINT_MOD, l) &&
        has_permission(&i) *
        UIntArray::seg(d, 0, 0, nil) *
        UIntArray::seg(d, 0, n, sublist(0, n, l)) $ (shifted) off_zero
  */
  /*@ Assert
        d == d@pre &&
        s == s@pre &&
        n == n@pre &&
        off > 0 &&
        n >= 0 &&
        n + off <= INT_MAX &&
        s == d + off * sizeof(unsigned int) &&
        Zlength(l) == n + off &&
        list_within_bound(UINT_MOD, l) &&
        has_permission(&i) *
        UIntArray::seg(d, 0, 0, nil) *
        UIntArray::seg(d, 0, n + off, sublist(0, n + off, l)) $ (shifted) off_pos
  */
  /*@ Inv
        $ (non_alias) non_alias:
          0 <= i && i <= n@pre &&
          UIntArray::full(d@pre, i, sublist(0, i, l)) *
          UIntArray::undef_seg(d@pre, i, n@pre);
        $ (shifted) off_zero:
          d == d@pre &&
          s == s@pre &&
          n == n@pre &&
          off == 0 &&
          n >= 0 &&
          s == d &&
          0 <= i &&
          i <= n@pre &&
          Zlength(l) == n@pre &&
          list_within_bound(UINT_MOD, l) &&
          UIntArray::seg(d@pre, 0, i, sublist(0, i, l)) *
          UIntArray::seg(d@pre, i, n@pre, sublist(i, n@pre, l));
        $ (shifted) off_pos:
          d == d@pre &&
          s == s@pre &&
          n == n@pre &&
          off > 0 &&
          n >= 0 &&
          n + off <= INT_MAX &&
          s == d + off * sizeof(unsigned int) &&
          0 <= i &&
          i <= n@pre &&
          Zlength(l) == n@pre + off &&
          list_within_bound(UINT_MOD, l) &&
          UIntArray::seg(d@pre, 0, i, sublist(off, off + i, l)) *
          UIntArray::seg(d@pre, i, n@pre + off, sublist(i, n@pre + off, l))
  */
  for (i = 0; i < n; i++) {
    /*@
      d == d@pre &&
      s == d &&
      0 <= i &&
      i < n@pre &&
      Zlength(l) == n@pre &&
      UIntArray::seg(d@pre, i, n@pre, sublist(i, n@pre, l))
      $ (shifted) off_zero
      which implies
      d == d@pre &&
      s == d &&
      UIntArray::seg(d@pre, i, i + 1, sublist(i, i + 1, l)) *
      UIntArray::seg(d@pre, i + 1, n@pre, sublist(i + 1, n@pre, l))
    */
    /*@
      d == d@pre &&
      s == s@pre &&
      s == d + off * sizeof(unsigned int) &&
      off > 0 &&
      0 <= i &&
      i < n@pre &&
      Zlength(l) == n@pre + off &&
      UIntArray::seg(d@pre, i, n@pre + off, sublist(i, n@pre + off, l))
      $ (shifted) off_pos
      which implies
      d == d@pre &&
      s == s@pre &&
      s == d + off * sizeof(unsigned int) &&
      UIntArray::seg(d@pre, i, i + 1, sublist(i, i + 1, l)) *
      UIntArray::seg(d@pre, i + 1, off + i, sublist(i + 1, off + i, l)) *
      UIntArray::seg(s@pre, i, i + 1, sublist(off + i, off + i + 1, l)) *
      UIntArray::seg(d@pre, off + i + 1, n@pre + off, sublist(off + i + 1, n@pre + off, l))
    */
    d[i] = s[i];
    /*@ off_zero ==> off_zero */
    /*@ off_pos ==> off_pos */
  }
}
