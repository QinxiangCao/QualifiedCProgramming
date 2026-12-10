/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib */
/*@ Printing Lean Name Z::eq := Eq */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib */
/*@ Extern Coq
 (TwoPathMaximum : Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (GridTableProgress : Z -> list Z -> list Z -> Z -> Prop)
 (Forall : {A} -> (A -> Prop) -> list A -> Prop)
 (Z::le : Z -> Z -> Prop)
 (Z::ge : Z -> Z -> Prop)
 (Z::eq : Z -> Z -> Prop)
*/
int P1004(int n, int *grid, int *dp)
/*@ With (g : list Z)
 Require 1 <= n && n <= 9 &&
   Forall(Z::le(0), g) && Forall(Z::ge(30), g) &&
   IntArray::full(grid, n*n, g) *
   IntArray::full_shape(dp, (n+1)*(n+1)*(n+1)*(n+1))
 Ensure TwoPathMaximum(n, g, n, n, n, n, __return) &&
   IntArray::full(grid, n*n, g) *
   IntArray::full_shape(dp, (n+1)*(n+1)*(n+1)*(n+1))
*/
{
    int w = n + 1;
    int size = w * w * w * w;
    /*@ Inv Assert exists table,
      n == n@pre && grid == grid@pre && dp == dp@pre &&
      1 <= n && n <= 9 && w == n+1 && size == w*w*w*w &&
 0 <= ((n*w+n)*w+n)*w+n && ((n*w+n)*w+n)*w+n < size &&
      0 <= t && t <= size &&
      Forall(Z::le(0), g) && Forall(Z::ge(30), g) &&
      Forall(Z::eq(0), sublist(0, t, table)) &&
      IntArray::full(grid, n*n, g) *
      IntArray::full(dp, size, table)
    */
    for (int t = 0; t < size; ++t)
        dp[t] = 0;
    /*@ Inv Assert exists values,
 n == n@pre && grid == grid@pre && dp == dp@pre &&
 1 <= n && n <= 9 && w == n+1 && size == w*w*w*w &&
 0 <= ((n*w+n)*w+n)*w+n && ((n*w+n)*w+n)*w+n < size &&
 1 <= i && i <= n + 1 &&
 Forall(Z::le(0), g) && Forall(Z::ge(30), g) &&
 GridTableProgress(n, g, values, ((i*w+1)*w+1)*w+1) &&
 Forall(Z::le(0), values) && Forall(Z::ge(1020), values) &&
 IntArray::full(grid, n*n, g) * IntArray::full(dp, size, values)
 */
 for (int i = 1; i <= n; ++i) {
        /*@ Inv Assert exists values,
 n == n@pre && grid == grid@pre && dp == dp@pre &&
 1 <= n && n <= 9 && w == n+1 && size == w*w*w*w &&
 0 <= ((n*w+n)*w+n)*w+n && ((n*w+n)*w+n)*w+n < size &&
 1 <= i && i <= n && 1 <= j && j <= n + 1 &&
 Forall(Z::le(0), g) && Forall(Z::ge(30), g) &&
 GridTableProgress(n, g, values, ((i*w+j)*w+1)*w+1) &&
 Forall(Z::le(0), values) && Forall(Z::ge(1020), values) &&
 IntArray::full(grid, n*n, g) * IntArray::full(dp, size, values)
 */
 for (int j = 1; j <= n; ++j) {
            /*@ Inv Assert exists values,
 n == n@pre && grid == grid@pre && dp == dp@pre &&
 1 <= n && n <= 9 && w == n+1 && size == w*w*w*w &&
 0 <= ((n*w+n)*w+n)*w+n && ((n*w+n)*w+n)*w+n < size &&
 1 <= i && i <= n && 1 <= j && j <= n && 1 <= x && x <= n + 1 &&
 Forall(Z::le(0), g) && Forall(Z::ge(30), g) &&
 GridTableProgress(n, g, values, ((i*w+j)*w+x)*w+1) &&
 Forall(Z::le(0), values) && Forall(Z::ge(1020), values) &&
 IntArray::full(grid, n*n, g) * IntArray::full(dp, size, values)
 */
 for (int x = 1; x <= n; ++x) {
                /*@ Inv Assert exists values,
 n == n@pre && grid == grid@pre && dp == dp@pre &&
 1 <= n && n <= 9 && w == n+1 && size == w*w*w*w &&
 0 <= ((n*w+n)*w+n)*w+n && ((n*w+n)*w+n)*w+n < size &&
 1 <= i && i <= n && 1 <= j && j <= n && 1 <= x && x <= n && 1 <= y && y <= n + 1 &&
 Forall(Z::le(0), g) && Forall(Z::ge(30), g) &&
 GridTableProgress(n, g, values, ((i*w+j)*w+x)*w+y) &&
 Forall(Z::le(0), values) && Forall(Z::ge(1020), values) &&
 IntArray::full(grid, n*n, g) * IntArray::full(dp, size, values)
 */
 for (int y = 1; y <= n; ++y) {
                    /*@ Assert exists values,
 n == n@pre && grid == grid@pre && dp == dp@pre &&
 1 <= n && n <= 9 && w == n+1 && size == w*w*w*w &&
 0 <= ((n*w+n)*w+n)*w+n && ((n*w+n)*w+n)*w+n < size &&
 1 <= i && i <= n && 1 <= j && j <= n &&
 1 <= x && x <= n && 1 <= y && y <= n &&
 0 <= (((i-1)*w+j)*w+x-1)*w+y && (((i-1)*w+j)*w+x-1)*w+y < size &&
 0 <= (((i-1)*w+j)*w+x)*w+y-1 && (((i-1)*w+j)*w+x)*w+y-1 < size &&
 0 <= ((i*w+j-1)*w+x-1)*w+y && ((i*w+j-1)*w+x-1)*w+y < size &&
 0 <= ((i*w+j-1)*w+x)*w+y-1 && ((i*w+j-1)*w+x)*w+y-1 < size &&
 0 <= ((i*w+j)*w+x)*w+y && ((i*w+j)*w+x)*w+y < size &&
 0 <= (i-1)*n+j-1 && (i-1)*n+j-1 < n*n &&
 0 <= (x-1)*n+y-1 && (x-1)*n+y-1 < n*n &&
 Forall(Z::le(0), g) && Forall(Z::ge(30), g) &&
 GridTableProgress(n, g, values, ((i*w+j)*w+x)*w+y) &&
 Forall(Z::le(0), values) && Forall(Z::ge(1020), values) &&
 IntArray::full(grid, n*n, g) * IntArray::full(dp, size, values)
 */
 if (i + j == x + y) {
                        int best = dp[(((i-1)*w+j)*w+x-1)*w+y];
                        int candidate = dp[(((i-1)*w+j)*w+x)*w+y-1];
                        if (candidate > best) best = candidate;
                        candidate = dp[((i*w+j-1)*w+x-1)*w+y];
                        if (candidate > best) best = candidate;
                        candidate = dp[((i*w+j-1)*w+x)*w+y-1];
                        if (candidate > best) best = candidate;
                        best += grid[(i-1)*n+j-1];
                        if (i != x)
                            best += grid[(x-1)*n+y-1];
                        dp[((i*w+j)*w+x)*w+y] = best;
                    }
                }
            }
        }
    }
    return dp[((n*w+n)*w+n)*w+n];
}
