/*@ Import Lean import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib */
/*@ Extern Coq (Forall : {A} -> (A -> Prop) -> list A -> Prop)
               (Z::ge : Z -> Z -> Prop)
               (Z::lt : Z -> Z -> Prop)
               (Permutation : list Z -> list Z -> Prop)
               (increasing : list Z -> Prop)
               (same_outside_range : list Z -> list Z -> Z -> Z -> Prop)
               (partitioned_at : list Z -> Z -> Z -> Z -> Prop)
               (range_nondecreasing : list Z -> Z -> Z -> Prop)
               (int_comparison : Z -> Z -> Z -> Prop)
               (int_compare_spec : Z -> FpSpec) */

/* Lomuto quicksort with a caller-supplied integer comparator.
 * A conforming comparator returns negative / zero / positive according to
 * the natural order of its arguments. It must not modify the array.
 */

/* int_compare_spec names the callback contract across loops and recursion.
 * The local unfolding exposes its |= form before each indirect call.
 */
typedef int (*int_compare_fn)(int, int);

/* Branching avoids the signed overflow possible with return x - y. */
int compare_int(int x, int y)
/*@ Require emp
    Ensure int_comparison(x, y, __return) && emp
*/
{
    if (x < y)
        return -1;
    if (x > y)
        return 1;
    return 0;
}

void swap(int *arr, int i, int j)
/*@ With (n : Z) (l : list Z)
    Require 0 <= i && i < n && 0 <= j && j < n &&
            IntArray::full(arr, n, l)
    Ensure IntArray::full(arr, n,
             replace_Znth(j, l[i], replace_Znth(i, l[j], l)))
*/
{
    int tmp = arr[i];
    arr[i] = arr[j];
    arr[j] = tmp;
}

int partition(int *arr, int n, int low, int high, int_compare_fn cmp)
/*@ With (l : list Z) (cmp0 : Z)
    Require cmp == cmp0 && 0 <= low && low <= high && high < n &&
            int_compare_spec(cmp0) &&
            IntArray::full(arr, n, l)
    Ensure low <= __return && __return <= high &&
            int_compare_spec(cmp0) &&
            exists l1,
              Permutation(l, l1) &&
              same_outside_range(l, l1, low, high) &&
              partitioned_at(l1, low, high, __return) &&
              IntArray::full(arr, n, l1)
*/
{
    int pivot = arr[high];
    int i = low - 1;
    /*@ Inv Assert
        int_compare_spec(cmp0) && int_compare_spec(cmp) &&
        exists l1,
          arr == arr@pre && n == n@pre &&
          low == low@pre && high == high@pre &&
          pivot == l[high] &&
          0 <= low && low <= high && high < n &&
          low - 1 <= i && i < j && j <= high &&
          Permutation(l, l1) &&
          same_outside_range(l, l1, low, high) &&
          l1[high] == pivot &&
          Forall(Z::ge(pivot), sublist(low, i + 1, l1)) &&
          Forall(Z::lt(pivot), sublist(i + 1, j, l1)) &&
          IntArray::full(arr, n, l1)
    */
    for (int j = low; j < high; j++) {
        /*@ int_compare_spec(cmp) which implies
              int_compare_spec(cmp) &&
              (cmp |= int (int x, int y)
                  Require emp
                  Ensure int_comparison(x, y, __return) && emp) */
        if (cmp(arr[j], pivot) <= 0) {
            i++;
            swap(arr, i, j);
        }
    }
    swap(arr, i + 1, high);
    return i + 1;
}

void quicksort_range(int *arr, int n, int left, int right, int_compare_fn cmp)
/*@ With (l : list Z)
    Require 0 <= n && 0 <= left && -1 <= right && right < n &&
            int_compare_spec(cmp) &&
            IntArray::full(arr, n, l)
    Ensure int_compare_spec(cmp) &&
            exists l1,
              Permutation(l, l1) &&
              same_outside_range(l, l1, left, right) &&
              range_nondecreasing(l1, left, right) &&
              IntArray::full(arr, n, l1)
*/
{
    if (left < right) {
        int p = partition(arr, n, left, right, cmp);
        if (p > left)
            quicksort_range(arr, n, left, p - 1, cmp);
        if (p < right)
            quicksort_range(arr, n, p + 1, right, cmp);
    }
}

void quicksort(int *arr, int n, int_compare_fn cmp)
/*@ With (l : list Z)
    Require 0 <= n && n <= 50000 &&
            int_compare_spec(cmp) &&
            IntArray::full(arr, n, l)
    Ensure int_compare_spec(cmp) &&
            exists l1,
              Permutation(l, l1) && increasing(l1) &&
              IntArray::full(arr, n, l1)
*/
{
    if (n > 0)
        quicksort_range(arr, n, 0, n - 1, cmp);
}

/* Instantiation with compare_int. Its body is verified above; its entry
 * contract also states registration in the function environment explicitly,
 * because the current generator does not infer registration from a C body.
 */
void quicksort_int(int *arr, int n)
/*@ With (l : list Z)
    Require 0 <= n && n <= 50000 &&
            int_compare_spec(compare_int) &&
            IntArray::full(arr, n, l)
    Ensure exists l1,
              Permutation(l, l1) && increasing(l1) &&
              IntArray::full(arr, n, l1)
*/
{
    quicksort(arr, n, compare_int);
}
