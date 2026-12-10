#include "qsort.h"

/*@ Import Coq Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_uchars_lib */

/*@ Extern Coq (qsort_byte_repr : list Z -> Z -> Assertion) */
/*@ Extern Coq (Z::le : Z -> Z -> Prop) */

static int cmp_uchar(const void *p, const void *q)
/*@ With (a : Z) (b : Z)
    Require 0 <= a && a <= 255 && 0 <= b && b <= 255 &&
            store(p, unsigned char, a) * store(q, unsigned char, b)
    Ensure __return == a - b && 0 <= a && a <= 255 && 0 <= b && b <= 255 &&
           store(p, unsigned char, a) * store(q, unsigned char, b)
*/
{
  return (int)*(const unsigned char *)p - (int)*(const unsigned char *)q;
}

void sort_uchars(unsigned char *base, size_t count)
/*@ With (values : list Z)
    Require count == Zlength(values) && count <= (UINT64_MAX / 10) &&
            UCharArray::full(base, count, values)
    Ensure exists result,
      Permutation(values, result) && Sorted(Z::le, result) &&
      UCharArray::full(base, count, result)
*/
{
  /*@ count <= (UINT64_MAX / 10) && UCharArray::full(base, count, values)
      which implies exists rows,
        count <= (UINT64_MAX / 10) &&
        UCharArray2::full(base, count, 1, rows) *
        qsort_reprs(qsort_byte_repr, values, rows)
  */
  /*@ Given rows */
  qsort(base, count, 1, cmp_uchar)
    /*@ where {A = Z} repr = qsort_byte_repr, le = Z::le,
                original = values, rows = rows */;
  /*@ Given result sorted_rows */
  /*@ UCharArray2::full(base, count, 1, sorted_rows) *
      qsort_reprs(qsort_byte_repr, result, sorted_rows)
      which implies UCharArray::full(base, count, result)
  */
}
