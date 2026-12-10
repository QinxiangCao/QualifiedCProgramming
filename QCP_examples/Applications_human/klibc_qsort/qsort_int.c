#include "qsort.h"

/*@ Import Coq Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_int_lib */
/*@ Extern Coq
    (Z::le : Z -> Z -> Prop)
    (Z::sgn : Z -> Z)
    (Znth : {A} -> Z -> list A -> A -> A)
*/

static int cmp_int(const void *p, const void *q)
/*@ With (a : Z) (b : Z)
    Require store(p, int, a) * store(q, int, b)
    Ensure __return == Z::sgn(a - b) &&
           store(p, int, a) * store(q, int, b)
*/
{
  const int left = *(const int *)p;
  const int right = *(const int *)q;
  return (left > right) - (left < right);
}

void qsort(void *base, size_t nmemb, size_t size,
           int (*compar)(const void *, const void *))
/*@ int_ascending <= pure_bytes
    With (original : list Z)
    Require size == sizeof(int) &&
            nmemb == Zlength(original) &&
            nmemb <= (UINT64_MAX / 10) &&
            compar == cmp_int && FnPtrSpec::cmp_int::default &&
            IntArray::full(base, nmemb, original)
    Ensure exists result,
      Permutation(original, result) && Sorted(Z::le, result) &&
      IntArray::full(base, nmemb, result)
*/;

void sort_ints(int *base, size_t count)
/*@ With (values : list Z)
    Require count <= (UINT64_MAX / 10) &&
            IntArray::full(base, count, values)
    Ensure exists result,
      Permutation(values, result) && Sorted(Z::le, result) &&
      IntArray::full(base, count, result)
*/
{
  qsort(base, count, sizeof(int), cmp_int) /*@ where (int_ascending) original = values */;
}

int median_of_three(int *base)
/*@ With (values : list Z)
    Require IntArray::full(base, 3, values)
    Ensure exists result,
      Permutation(values, result) && Sorted(Z::le, result) &&
      __return == Znth(1, result, 0) &&
      IntArray::full(base, 3, result)
*/
{
  qsort(base, 3, sizeof(int), cmp_int) /*@ where (int_ascending) original = values */;
  /*@ Given result */
  return base[1];
}
