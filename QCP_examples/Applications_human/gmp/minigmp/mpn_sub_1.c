#include "gmp/minigmp/gmp_def.h"

unsigned int
mpn_sub_1(unsigned int *rp, unsigned int *ap, int n, unsigned int b)
/*@ rp_eq_ap
  With val b0
  Require
    rp == ap && n > 0 && b == b0 && 0 <= b0 && b0 <= UINT_MAX &&
    mpd_store_Z(UINT_MOD, ap, val, n)
  Ensure exists val',
    (val' - __return * Z::pow(UINT_MOD, n) == val - b0) &&
    rp == ap &&
    mpd_store_Z(UINT_MOD, rp, val', n)
*/
/*@ non_alias
  With val b0
  Require
    rp != ap && n > 0 && b == b0 && 0 <= b0 && b0 <= UINT_MAX &&
    mpd_store_Z(UINT_MOD, ap, val, n) *
    UIntArray::undef_full(rp, n)
  Ensure exists val',
    (val' - __return * Z::pow(UINT_MOD, n) == val - b0) &&
    mpd_store_Z(UINT_MOD, ap, val, n) *
    mpd_store_Z(UINT_MOD, rp, val', n)
*/;

unsigned int
mpn_sub_1(unsigned int *rp, unsigned int *ap, int n, unsigned int b)
/*@ basic <= non_alias
  With val
  Require
    n > 0 && 0 <= b && b <= UINT_MAX &&
    mpd_store_Z(UINT_MOD, ap, val, n) *
    UIntArray::undef_full(rp, n)
  Ensure
    exists val',
    mpd_store_Z(UINT_MOD, ap, val, n) *
    mpd_store_Z(UINT_MOD, rp, val', n) &&
    (val' - __return * Z::pow(UINT_MOD, n) == val - b@pre)
*/;

unsigned int
mpn_sub_1(unsigned int *rp, unsigned int *ap, int n, unsigned int b)
/*@ rp_eq_ap */
/*@ non_alias */
{
  /*@
    mpd_store_Z(UINT_MOD, ap, val, n)
    $ (rp_eq_ap) rp_eq_ap
    which implies
    exists l,
      Zlength(l) == n &&
      list_to_Z(UINT_MOD, l) == val &&
      list_within_bound(UINT_MOD, l) &&
      UIntArray::full(ap, n, l)
  */
  /*@
    mpd_store_Z(UINT_MOD, ap, val, n)
    $ (non_alias) non_alias
    which implies
    exists l,
      Zlength(l) == n &&
      list_to_Z(UINT_MOD, l) == val &&
      list_within_bound(UINT_MOD, l) &&
      UIntArray::full(ap, n, l)
  */
  /*@ Given l */
  int i;
  i = 0;
  /*@
    n >= 0 && UIntArray::full(ap, n, l)
    $ (rp_eq_ap) rp_eq_ap
    which implies
    n >= 0 &&
    UIntArray::seg(ap, 0, 0, nil) *
    UIntArray::seg(ap, 0, Zlength(l), sublist(0, Zlength(l), l))
  */
  /*@
    rp == ap &&
    UIntArray::seg(ap, 0, 0, nil) *
    UIntArray::seg(ap, 0, Zlength(l), sublist(0, Zlength(l), l))
    $ (rp_eq_ap) rp_eq_ap
    which implies
    rp == ap &&
    UIntArray::seg(rp, 0, 0, nil) *
    UIntArray::seg(rp, 0, Zlength(l), sublist(0, Zlength(l), l))
  */
  /*@ Assert
      b == b0 && 0 <= b && b <= UINT_MAX &&
      i == 0 && rp == ap &&
      rp == rp@pre && ap == ap@pre && n == n@pre &&
      n > 0 &&
      Zlength(l) == n &&
      list_to_Z(UINT_MOD, l) == val &&
      list_within_bound(UINT_MOD, l) &&
      UIntArray::seg(rp, 0, 0, nil) *
      UIntArray::seg(rp, 0, Zlength(l), sublist(0, Zlength(l), l))
      $ (rp_eq_ap) rp_eq_ap
  */
  /*@ Assert
      b == b0 && 0 <= b && b <= UINT_MAX &&
      i == 0 && rp != ap &&
      rp == rp@pre && ap == ap@pre && n == n@pre &&
      n > 0 &&
      Zlength(l) == n &&
      list_to_Z(UINT_MOD, l) == val &&
      list_within_bound(UINT_MOD, l) &&
      UIntArray::full(ap, n, l) *
      UIntArray::undef_full(rp, n)
      $ (non_alias) non_alias
  */
  /*@ Branch name rp_eq_ap: rp == ap $ (rp_eq_ap) */
  /*@ Branch name non_alias: rp != ap $ (non_alias) */
  do
    {
      /*@
        rp == ap && rp == rp@pre && ap == ap@pre && n == n@pre &&
        UIntArray::seg(rp, i, Zlength(l), sublist(i, Zlength(l), l))
        $ (rp_eq_ap) rp_eq_ap
        which implies
        rp == ap && rp == rp@pre && ap == ap@pre && n == n@pre &&
        UIntArray::seg(ap, i, Zlength(l), sublist(i, Zlength(l), l))
      */
      unsigned int a = ap[i];
      unsigned int cy = a < b;
      /*@
        rp == ap && rp == rp@pre && ap == ap@pre && n == n@pre &&
        UIntArray::seg(ap, i, Zlength(l), sublist(i, Zlength(l), l))
        $ (rp_eq_ap) rp_eq_ap
        which implies
        rp == ap && rp == rp@pre && ap == ap@pre && n == n@pre &&
        UIntArray::seg(rp, i, Zlength(l), sublist(i, Zlength(l), l))
      */
      rp[i] = a - b;
      b = cy;
      ++i;
    }
  /*@ Inv
    rp_eq_ap:
    Assert
    exists l' val1 val2,
      1 <= i && i <= n && 0 <= b && b <= 1 &&
      rp == ap &&
      rp == rp@pre && ap == ap@pre && n == n@pre &&
      n > 0 &&
      Zlength(l') == i &&
      list_to_Z(UINT_MOD, sublist(0, i, l)) == val1 &&
      list_to_Z(UINT_MOD, l') == val2 &&
      list_within_bound(UINT_MOD, l') &&
      list_within_bound(UINT_MOD, l) &&
      Zlength(l) == n &&
      list_to_Z(UINT_MOD, l) == val &&
      val2 - b * Z::pow(UINT_MOD, i) == val1 - b0 &&
      UIntArray::seg(rp, 0, i, l') *
      UIntArray::seg(rp, i, Zlength(l), sublist(i, Zlength(l), l));
    non_alias:
    Assert
    exists l' val1 val2,
      1 <= i && i <= n && 0 <= b && b <= 1 &&
      rp != ap &&
      rp == rp@pre && ap == ap@pre && n == n@pre &&
      n > 0 &&
      Zlength(l') == i &&
      list_to_Z(UINT_MOD, sublist(0, i, l)) == val1 &&
      list_to_Z(UINT_MOD, l') == val2 &&
      list_within_bound(UINT_MOD, l') &&
      list_within_bound(UINT_MOD, l) &&
      Zlength(l) == n &&
      list_to_Z(UINT_MOD, l) == val &&
      val2 - b * Z::pow(UINT_MOD, i) == val1 - b0 &&
      UIntArray::full(ap, n, l) *
      UIntArray::seg(rp, 0, i, l') *
      UIntArray::undef_seg(rp, i, n)
  */
  while (i < n);

  return b;
}
