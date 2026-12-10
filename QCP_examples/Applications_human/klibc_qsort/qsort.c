/*
 * qsort and memswap adapted from klibc 2.0.14, usr/klibc/qsort.c
 * and usr/klibc/memswap.c. Algorithm: combsort.
 * https://www.kernel.org/pub/linux/libs/klibc/
 *
 * This example uses a 64-bit size_t declared in qsort.h.
 */
#include "qsort.h"

/*@ Extern Coq
    (qsort_element_at : {A} -> (list Z -> A -> Assertion) ->
        Z -> Z -> A -> Assertion)
    (qsort_comparison : {A} -> (A -> A -> Prop) -> A -> A -> Z -> Prop)
    (UCharArray2::missing : Z -> list Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
    (qsort_reprs_missing : {A} -> (list Z -> A -> Assertion) ->
        list Z -> list A -> list (list Z) -> Assertion)
    (qsort_at : {A} -> list A -> Z -> A -> Prop)
    (qsort_replace_pair : {A} -> list A -> Z -> Z -> A -> A -> list A)
    (qsort_prefix_ordered : {A} -> (A -> A -> Prop) -> list A -> Z -> Prop)
    (qsort_swap_progress : list Z -> list Z -> Z -> Z -> list Z)
*/

static void memswap(unsigned char *p, unsigned char *q, size_t n)
/*@ With (left : list Z) (right : list Z)
    Require 0 <= n && Zlength(left) == n && Zlength(right) == n &&
            UCharArray::full(p, n, left) * UCharArray::full(q, n, right)
    Ensure UCharArray::full(p, n, right) * UCharArray::full(q, n, left)
*/
{
  /*@ Inv Assert
      p == p@pre && q == q@pre && n == n@pre && 0 <= i && i <= n &&
      Zlength(left) == n && Zlength(right) == n &&
      UCharArray::full(p, n, qsort_swap_progress(left, right, i, n)) *
      UCharArray::full(q, n, qsort_swap_progress(right, left, i, n))
  */
  for (size_t i = 0; i < n; i++) {
    unsigned char tmp = p[i];
    p[i] = q[i];
    q[i] = tmp;
  }
}

static inline size_t newgap(size_t gap)
/*@ Require 1 <= gap && gap <= (UINT64_MAX / 10) && emp
    Ensure 1 <= __return && __return <= gap &&
           (gap <= 1 || __return < gap) && emp
*/
{
  gap = (gap * 10) / 13;
  if (gap == 9 || gap == 10)
    gap = 11;
  if (gap < 1)
    gap = 1;
  return gap;
}

/* The next two functions expose and restore two nonoverlapping array slots. */
static void qsort_open_pair(unsigned char *base, size_t size, size_t i,
                            size_t j)
/*@ With {A} (repr : list Z -> A -> Assertion)
         (values : list A) (rows : list (list Z))
    Require 0 <= i && i < j && j < Zlength(values) &&
            UCharArray2::full(base, Zlength(values), size, rows) *
            qsort_reprs(repr, values, rows)
    Ensure exists a b,
        qsort_at(values, i, a) && qsort_at(values, j, b) &&
        Zlength(rows) == Zlength(values) &&
        UCharArray2::missing(base, cons(i, cons(j, nil)), 0, Zlength(values), size, rows) *
        qsort_reprs_missing(repr, cons(i, cons(j, nil)), values, rows) *
        qsort_element_at(repr, base + i * size, size, a) *
        qsort_element_at(repr, base + j * size, size, b)
*/
{}

static void qsort_close_pair(unsigned char *base, size_t size, size_t i,
                             size_t j)
/*@ With {A} (repr : list Z -> A -> Assertion)
         (values : list A) (rows : list (list Z)) (a : A) (b : A)
    Require 0 <= i && i < j && j < Zlength(values) &&
            Zlength(rows) == Zlength(values) &&
            UCharArray2::missing(base, cons(i, cons(j, nil)), 0, Zlength(values), size, rows) *
            qsort_reprs_missing(repr, cons(i, cons(j, nil)), values, rows) *
            qsort_element_at(repr, base + i * size, size, a) *
            qsort_element_at(repr, base + j * size, size, b)
    Ensure exists sorted_rows,
        UCharArray2::full(base, Zlength(values), size, sorted_rows) *
        qsort_reprs(repr, qsort_replace_pair(values, i, j, a, b), sorted_rows)
*/
{}

static void qsort_swap_elements(unsigned char *p, unsigned char *q, size_t size)
/*@ With {A} (repr : list Z -> A -> Assertion)
         (a : A) (b : A)
    Require qsort_element_at(repr, p, size, a) *
            qsort_element_at(repr, q, size, b)
    Ensure qsort_element_at(repr, p, size, b) *
           qsort_element_at(repr, q, size, a)
*/
{
  /*@ qsort_element_at(repr, p, size, a) *
      qsort_element_at(repr, q, size, b)
      which implies exists left right,
          0 <= size && Zlength(left) == size && Zlength(right) == size &&
          UCharArray::full(p, size, left) * UCharArray::full(q, size, right) *
          repr(left, a) * repr(right, b)
  */
  /*@ Given left right */
  memswap(p, q, size) /*@ where left = left, right = right */;
}

void qsort(void *base, size_t nmemb, size_t size,
           int (*compar)(const void *, const void *))
/*@ default */
{
  size_t gap = nmemb;
  unsigned char *bytes = base;

  if (!nmemb)
    return;

  /* Capture the array bounds for the nested comparator specification. */
  /*@ qsort_cmp_spec(repr, le, base@pre, nmemb@pre, size@pre, compar)
      which implies exists slot_base slot_count slot_size,
          slot_base == base@pre && slot_count == nmemb@pre && slot_size == size@pre &&
          qsort_cmp_spec(repr, le, slot_base, slot_count, slot_size, compar)
  */
  /*@ Given slot_base slot_count slot_size */

  /*@ Inv Assert
      base == base@pre && bytes == base && size == slot_size && slot_size ==
     size@pre && nmemb == nmemb@pre && compar == compar@pre &&
     qsort_total_preorder(le) && 1 <= gap && gap <= nmemb && 0 < size && nmemb
     <= (UINT64_MAX / 10) && nmemb * size <= UINT64_MAX &&
      slot_base == base && slot_count == nmemb &&
      qsort_cmp_spec(repr, le, slot_base, slot_count, slot_size, compar) &&
      exists values current_rows,
          Zlength(values) == nmemb && Permutation(original, values) &&
          UCharArray2::full(base, Zlength(values), slot_size, current_rows) *
          qsort_reprs(repr, values, current_rows)
  */
  while (1) {
    gap = newgap(gap);
    int swapped = 0;
    /*@ Inv Assert
        base == base@pre && bytes == base && size == slot_size && slot_size ==
       size@pre && nmemb == nmemb@pre && compar == compar@pre &&
       qsort_total_preorder(le) && 1 <= gap && gap <= nmemb && 0 < size && nmemb
       <= (UINT64_MAX / 10) && nmemb * size <= UINT64_MAX && 0 <= i
       && i <= nmemb - gap && slot_base == base && slot_count == nmemb &&
       qsort_cmp_spec(repr, le, slot_base, slot_count, slot_size, compar) &&
        exists values current_rows,
            Zlength(values) == nmemb && Permutation(original, values) &&
            ((gap == 1 && swapped == 0) => qsort_prefix_ordered(le, values, i))
       && UCharArray2::full(base, Zlength(values), slot_size, current_rows) *
          qsort_reprs(repr, values, current_rows)
    */
    for (size_t i = 0; i < nmemb - gap; i++) {
      /*@ Given values current_rows */
      size_t j = i + gap;
      unsigned char *p1 = bytes + i * size;
      unsigned char *p2 = bytes + j * size;
      /*@ p1 == bytes + i * slot_size && p2 == bytes + j * slot_size */
      qsort_open_pair(bytes, size, i, j)
        /*@ where {A = A} repr = repr, values = values,
                    rows = current_rows */;
      /*@ Given a b */
      /*@ qsort_cmp_spec(repr, le, slot_base, slot_count, slot_size, compar) which implies
          (compar |= int (void *p, void *q)
              With x y
              Require qsort_slot_address(slot_base, slot_count, slot_size, p) &&
                      qsort_slot_address(slot_base, slot_count, slot_size, q) &&
                      qsort_element_at(repr, p, slot_size, x) *
                      qsort_element_at(repr, q, slot_size, y)
              Ensure qsort_comparison(le, x, y, __return) &&
                     qsort_element_at(repr, p, slot_size, x) *
                     qsort_element_at(repr, q, slot_size, y))
      */
      int order = compar(p1, p2) /*@ where x = a, y = b */;
      if (order > 0) {
        qsort_swap_elements(p1, p2, size)
          /*@ where {A = A} repr = repr, a = a, b = b */;
        qsort_close_pair(bytes, size, i, j)
          /*@ where {A = A} repr = repr,
                      values = values, rows = current_rows, a = b, b = a */;
        swapped = 1;
      } else {
        qsort_close_pair(bytes, size, i, j)
          /*@ where {A = A} repr = repr,
                      values = values, rows = current_rows, a = a, b = b */;
      }
    }
    if (gap == 1 && !swapped)
      return;
  }
}
