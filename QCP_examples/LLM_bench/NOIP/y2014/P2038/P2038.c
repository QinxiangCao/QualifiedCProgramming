#include "../../../../verification/int_array_def.h"

/*@ Extern
 (WirelessCoverage : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z)
 (WirelessPre : list Z -> list Z -> list Z -> Z -> Z -> Prop)
 (WirelessSpec : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (WirelessPrefix : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2038.wireless_lib */


int wireless_score(int *px, int *py, int *weight, int n, int d, int x, int y)
/*@ With (lx : list Z) (ly : list Z) (lw : list Z)
    Require 1 <= n && n <= 20 && 1 <= d && d <= 20 &&
      WirelessPre(lx, ly, lw, n, d) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, lx, 0) && Znth(q, lx, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, ly, 0) && Znth(q, ly, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 1 <= Znth(q, lw, 0) && Znth(q, lw, 0) <= 1000000) &&
      0 <= x && x <= 128 && 0 <= y && y <= 128 &&
      IntArray::full(px, n, lx) * IntArray::full(py, n, ly) * IntArray::full(weight, n, lw)
    Ensure __return == WirelessCoverage(lx, ly, lw, d, x, y, n) &&
      0 <= __return && __return <= n * 1000000 &&
      IntArray::full(px, n, lx) * IntArray::full(py, n, ly) * IntArray::full(weight, n, lw)
 */
{
    int score = 0;
    int i = 0;
    /*@ Inv Assert
      px == px@pre && py == py@pre && weight == weight@pre &&
      n == n@pre && d == d@pre &&
      x == x@pre && y == y@pre &&
      1 <= n && n <= 20 && 1 <= d && d <= 20 &&
      WirelessPre(lx, ly, lw, n, d) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, lx, 0) && Znth(q, lx, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, ly, 0) && Znth(q, ly, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 1 <= Znth(q, lw, 0) && Znth(q, lw, 0) <= 1000000) &&
      0 <= x && x <= 128 && 0 <= y && y <= 128 &&
      0 <= i && i <= n && 0 <= score && score <= i * 1000000 &&
      score == WirelessCoverage(lx, ly, lw, d, x, y, i) &&
      IntArray::full(px, n, lx) * IntArray::full(py, n, ly) * IntArray::full(weight, n, lw) by array_length
     */
    while (i < n) {
        int a = px[i];
        int b = py[i];
        if (x - d <= a && a <= x + d && y - d <= b && b <= y + d)
            score = score + weight[i];
        i = i + 1;
    }
    return score;
}

void wireless(int *px, int *py, int *weight, int n, int d,
              int *out_count, int *out_max)
/*@ With (lx : list Z) (ly : list Z) (lw : list Z)
    Require 1 <= n && n <= 20 && 1 <= d && d <= 20 &&
      WirelessPre(lx, ly, lw, n, d) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, lx, 0) && Znth(q, lx, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, ly, 0) && Znth(q, ly, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 1 <= Znth(q, lw, 0) && Znth(q, lw, 0) <= 1000000) &&
      IntArray::full(px, n, lx) * IntArray::full(py, n, ly) * IntArray::full(weight, n, lw) * undef_data_at(out_count, int) * undef_data_at(out_max, int)
    Ensure exists ways best,
      WirelessSpec(lx, ly, lw, d, ways, best) &&
      IntArray::full(px, n, lx) * IntArray::full(py, n, ly) * IntArray::full(weight, n, lw) *
      data_at(out_count, int, ways) * data_at(out_max, int, best)
 */
{
    int maximum = 0;
    int count = 0;
    int x = 0;
    /*@ Inv Assert
      px == px@pre && py == py@pre && weight == weight@pre &&
      n == n@pre && d == d@pre &&
      out_count == out_count@pre && out_max == out_max@pre &&
      1 <= n && n <= 20 && 1 <= d && d <= 20 &&
      WirelessPre(lx, ly, lw, n, d) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, lx, 0) && Znth(q, lx, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, ly, 0) && Znth(q, ly, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 1 <= Znth(q, lw, 0) && Znth(q, lw, 0) <= 1000000) &&
      0 <= x && x <= 129 &&
      0 <= maximum && maximum <= n * 1000000 &&
      0 <= count && count <= 129 * x &&
      WirelessPrefix(lx, ly, lw, d, x, 0, maximum, count) &&
      IntArray::full(px, n, lx) * IntArray::full(py, n, ly) * IntArray::full(weight, n, lw) * undef_data_at(out_count, int) * undef_data_at(out_max, int) by array_length
     */
    while (x <= 128) {
        int y = 0;
        /*@ Inv Assert
          px == px@pre && py == py@pre && weight == weight@pre &&
      n == n@pre && d == d@pre &&
      out_count == out_count@pre && out_max == out_max@pre &&
          1 <= n && n <= 20 && 1 <= d && d <= 20 &&
      WirelessPre(lx, ly, lw, n, d) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, lx, 0) && Znth(q, lx, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 0 <= Znth(q, ly, 0) && Znth(q, ly, 0) <= 128) &&
      (forall q, 0 <= q && q < n => 1 <= Znth(q, lw, 0) && Znth(q, lw, 0) <= 1000000) &&
          0 <= x && x <= 128 && 0 <= y && y <= 129 &&
          0 <= maximum && maximum <= n * 1000000 &&
          0 <= count && count <= 129 * x + y &&
          WirelessPrefix(lx, ly, lw, d, x, y, maximum, count) &&
          IntArray::full(px, n, lx) * IntArray::full(py, n, ly) * IntArray::full(weight, n, lw) * undef_data_at(out_count, int) * undef_data_at(out_max, int) by array_length
         */
        while (y <= 128) {
            int score = wireless_score(px, py, weight, n, d, x, y);
            if (score > maximum) {
                maximum = score;
                count = 1;
            } else {
                if (score == maximum)
                    count = count + 1;
            }
            y = y + 1;
        }
        x = x + 1;
    }
    *out_count = count;
    *out_max = maximum;
}
