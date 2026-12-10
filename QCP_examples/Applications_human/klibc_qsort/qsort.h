#ifndef QCP_KLIBC_QSORT_H
#define QCP_KLIBC_QSORT_H

typedef unsigned long long size_t;

/*@ Import Coq Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib */
/*@ Extern Coq
    (Sorted : {A} -> (A -> A -> Prop) -> list A -> Prop)
    (Permutation : {A} -> list A -> list A -> Prop)
    (Forall2 : {A B} -> (A -> B -> Prop) -> list A -> list B -> Prop)
    (qsort_pure_repr : {A} -> (list Z -> A -> Prop) -> list Z -> A -> Assertion)
    (qsort_total_preorder : {A} -> (A -> A -> Prop) -> Prop)
    (qsort_cmp_spec : {A} -> (list Z -> A -> Assertion) ->
        (A -> A -> Prop) -> Z -> Z -> Z -> Z -> FpSpec)
    (qsort_slot_address : Z -> Z -> Z -> Z -> Prop)
    (UCharArray2::full : Z -> Z -> Z -> list (list Z) -> Assertion)
    (qsort_reprs : {A} -> (list Z -> A -> Assertion) ->
        list A -> list (list Z) -> Assertion)
*/

void qsort(void *base, size_t nmemb, size_t size,
           int (*compar)(const void *, const void *))
/*@ With {A} (repr : list Z -> A -> Assertion)
         (le : A -> A -> Prop)
         (original : list A) (rows : list (list Z))
    Require 0 < size &&
            nmemb == Zlength(original) &&
            nmemb <= (UINT64_MAX / 10) &&
            nmemb * size <= UINT64_MAX &&
            qsort_total_preorder(le) &&
            qsort_cmp_spec(repr, le, base, nmemb, size, compar) &&
            UCharArray2::full(base, nmemb, size, rows) *
            qsort_reprs(repr, original, rows)
    Ensure exists result sorted_rows,
        Permutation(original, result) && Sorted(le, result) &&
        UCharArray2::full(base, nmemb, size, sorted_rows) *
        qsort_reprs(repr, result, sorted_rows)
*/
/*@ pure_bytes <= default
    With {A} (repr : list Z -> A -> Prop) (le : A -> A -> Prop)
         (original : list A) (rows : list (list Z))
    Require 0 < size &&
            nmemb == Zlength(original) &&
            nmemb <= (UINT64_MAX / 10) &&
            nmemb * size <= UINT64_MAX &&
            qsort_total_preorder(le) &&
            qsort_cmp_spec(qsort_pure_repr(repr), le, base, nmemb, size, compar) &&
            Forall2(repr, rows, original) &&
            UCharArray2::full(base, nmemb, size, rows)
    Ensure exists result sorted_rows,
        Permutation(original, result) && Sorted(le, result) &&
        Forall2(repr, sorted_rows, result) &&
        UCharArray2::full(base, nmemb, size, sorted_rows)
*/;

#endif
