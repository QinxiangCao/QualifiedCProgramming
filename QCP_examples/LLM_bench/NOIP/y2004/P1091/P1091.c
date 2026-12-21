/*@ Extern
      (Z::le : Z -> Z -> Prop)
      (Z::ge : Z -> Z -> Prop)
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (eq : {A} -> A -> A -> Prop)
      (ChoirDPLeftPrefix : list Z -> list Z -> Z -> Prop)
      (ChoirLeftInnerProgress : list Z -> list Z -> Z -> Z -> Prop)
      (ChoirDPRightSuffix : list Z -> list Z -> Z -> Prop)
      (ChoirRightInnerProgress : list Z -> list Z -> Z -> Z -> Prop)
      (ChoirBestPrefix : list Z -> Z -> Z -> Prop)
      (ChoirMinimumRemovals : list Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1091.P1091_lib */

int choir_singing(int *heights, int n)
/*@ With (values : list Z)
    Require
      2 <= n && n <= 100 &&
      Forall(Z::le(130), values) && Forall(Z::ge(230), values) &&
      IntArray::full(heights, n, values)
    Ensure
      ChoirMinimumRemovals(values, __return) &&
      IntArray::full(heights, n, values)
 */
{
    int increasing[100];
    int decreasing[100];

    /*@ Inv Assert
      exists left_written right_written,
      heights == heights@pre && n == n@pre &&
      2 <= n && n <= 100 &&
      0 <= i && i <= n &&
      Forall(eq(1), left_written) &&
      Forall(eq(1), right_written) &&
      IntArray::full(heights, n, values) *
      IntArray::seg(increasing, 0, i, left_written) *
      IntArray::undef_seg(increasing, i, n) *
      IntArray::undef_seg(increasing, n, 100) *
      IntArray::seg(decreasing, 0, i, right_written) *
      IntArray::undef_seg(decreasing, i, n) *
      IntArray::undef_seg(decreasing, n, 100)
   */
    for (int i = 0; i < n; ++i) {
        increasing[i] = 1;
        decreasing[i] = 1;
    }
    /*@ Inv Assert
      exists left_values right_values,
      heights == heights@pre && n == n@pre &&
      2 <= n && n <= 100 &&
      0 <= i && i <= n &&
      ChoirDPLeftPrefix(values, left_values, i) &&
      Forall(eq(1), right_values) &&
      IntArray::full(heights, n, values) *
      IntArray::full(increasing, n, left_values) *
      IntArray::undef_seg(increasing, n, 100) *
      IntArray::full(decreasing, n, right_values) *
      IntArray::undef_seg(decreasing, n, 100)
   */
    for (int i = 0; i < n; ++i) {
        /*@ Inv Assert
        exists left_values right_values,
        heights == heights@pre && n == n@pre &&
        2 <= n && n <= 100 &&
        0 <= i && i < n &&
        -1 <= j && j < i &&
        ChoirLeftInnerProgress(values, left_values, i, j + 1) &&
        Forall(eq(1), right_values) &&
        IntArray::full(heights, n, values) *
        IntArray::full(increasing, n, left_values) *
      IntArray::undef_seg(increasing, n, 100) *
        IntArray::full(decreasing, n, right_values) *
      IntArray::undef_seg(decreasing, n, 100)
     */
        for (int j = i - 1; j >= 0; --j) {
            if (heights[j] < heights[i] && increasing[j] + 1 > increasing[i]) {
                increasing[i] = increasing[j] + 1;
            }
        }
    }
    /*@ Inv Assert
      exists left_values right_values,
      heights == heights@pre && n == n@pre &&
      2 <= n && n <= 100 &&
      0 <= i + 1 && i + 1 <= n &&
      ChoirDPLeftPrefix(values, left_values, n) &&
      ChoirDPRightSuffix(values, right_values, i + 1) &&
      IntArray::full(heights, n, values) *
      IntArray::full(increasing, n, left_values) *
      IntArray::undef_seg(increasing, n, 100) *
      IntArray::full(decreasing, n, right_values) *
      IntArray::undef_seg(decreasing, n, 100)
   */
    for (int i = n - 1; i >= 0; --i) {
        /*@ Inv Assert
        exists left_values right_values,
        heights == heights@pre && n == n@pre &&
        2 <= n && n <= 100 &&
        0 <= i && i < n &&
        i + 1 <= j && j <= n &&
        ChoirDPLeftPrefix(values, left_values, n) &&
        ChoirRightInnerProgress(values, right_values, i, j) &&
        IntArray::full(heights, n, values) *
        IntArray::full(increasing, n, left_values) *
      IntArray::undef_seg(increasing, n, 100) *
        IntArray::full(decreasing, n, right_values) *
      IntArray::undef_seg(decreasing, n, 100)
     */
        for (int j = i + 1; j < n; ++j) {
            if (heights[j] < heights[i] && decreasing[j] + 1 > decreasing[i]) {
                decreasing[i] = decreasing[j] + 1;
            }
        }
    }
    int best = 0;
    /*@ Inv Assert
      exists left_values right_values,
      heights == heights@pre && n == n@pre &&
      2 <= n && n <= 100 &&
      0 <= i && i < n &&
      0 <= best && best <= n &&
      ChoirDPLeftPrefix(values, left_values, n) &&
      ChoirDPRightSuffix(values, right_values, 0) &&
      ChoirBestPrefix(values, i, best) &&
      IntArray::full(heights, n, values) *
      IntArray::full(increasing, n, left_values) *
      IntArray::undef_seg(increasing, n, 100) *
      IntArray::full(decreasing, n, right_values) *
      IntArray::undef_seg(decreasing, n, 100)
      ||
      (heights == heights@pre && n == n@pre &&
       i == n && 0 <= best && best <= n &&
       ChoirMinimumRemovals(values, n - best) &&
       IntArray::full(heights, n, values) *
       IntArray::undef_full(increasing, 100) *
       IntArray::undef_full(decreasing, 100))
   */
    for (int i = 0; i < n; ++i) {
        int length = increasing[i] + decreasing[i] - 1;
        if (length > best) {
            best = length;
        }
    }
    return n - best;
}
