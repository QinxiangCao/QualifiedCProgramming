/*@ Extern
      (SquaredDistance : Z -> Z -> Z -> Z -> Z)
      (MissileInput : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (MissileSpec : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (MissileBuckets : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Prop)
      (MissileRemainingRadius : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (MissilePartialOptimum : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1158.missile_lib */
/* Logical declarations end here; function contracts follow. */

int squared_distance(int x, int y, int center_x, int center_y)
/*@ Require
      -1000 <= x && x <= 1000 && -1000 <= y && y <= 1000 &&
      -1000 <= center_x && center_x <= 1000 &&
      -1000 <= center_y && center_y <= 1000
    Ensure __return == SquaredDistance(x, y, center_x, center_y) &&
      0 <= __return && __return <= 8000000
*/
{
    int dx = x - center_x;
    int dy = y - center_y;
    return dx * dx + dy * dy;
}

int missile_interception(int *x, int *y, int n,
                         int x1, int y1, int x2, int y2,
                         int bound, int *bucket)
/*@ With (xs : list Z) (ys : list Z)
    Require
      1 <= n && n <= 100000 && 0 <= bound && bound <= 8000000 &&
      -1000 <= x1 && x1 <= 1000 && -1000 <= y1 && y1 <= 1000 &&
      -1000 <= x2 && x2 <= 1000 && -1000 <= y2 && y2 <= 1000 &&
      MissileInput(xs, ys, x1, y1, x2, y2, n, bound) &&
      IntArray::full(x, n, xs) * IntArray::full(y, n, ys) *
      IntArray::undef_full(bucket, bound + 1)
    Ensure exists buckets,
      MissileSpec(xs, ys, x1, y1, x2, y2, __return) &&
      IntArray::full(x, n, xs) * IntArray::full(y, n, ys) *
      IntArray::full(bucket, bound + 1, buckets)
*/
{
    int radius = 0;
    /*@ Inv Assert exists zeroes,
        x == x@pre && y == y@pre && n == n@pre &&
        x1 == x1@pre && y1 == y1@pre && x2 == x2@pre && y2 == y2@pre &&
        bound == bound@pre && bucket == bucket@pre &&
        1 <= n && n <= 100000 && 0 <= bound && bound <= 8000000 &&
        -1000 <= x1 && x1 <= 1000 && -1000 <= y1 && y1 <= 1000 &&
        -1000 <= x2 && x2 <= 1000 && -1000 <= y2 && y2 <= 1000 &&
        0 <= radius && radius <= bound + 1 &&
        MissileInput(xs, ys, x1, y1, x2, y2, n, bound) &&
        (forall (k : Z), 0 <= k && k < radius => Znth(k, zeroes, 0) == 0) &&
        IntArray::full(x, n, xs) * IntArray::full(y, n, ys) *
        IntArray::seg(bucket, 0, radius, zeroes) *
        IntArray::undef_seg(bucket, radius, bound + 1)
        by array_length
    */
    while (radius <= bound) {
        bucket[radius] = 0;
        radius = radius + 1;
    }
    int point = 0;
    /*@ Inv Assert exists buckets,
        x == x@pre && y == y@pre && n == n@pre &&
        x1 == x1@pre && y1 == y1@pre && x2 == x2@pre && y2 == y2@pre &&
        bound == bound@pre && bucket == bucket@pre &&
        1 <= n && n <= 100000 && 0 <= bound && bound <= 8000000 &&
        -1000 <= x1 && x1 <= 1000 && -1000 <= y1 && y1 <= 1000 &&
        -1000 <= x2 && x2 <= 1000 && -1000 <= y2 && y2 <= 1000 &&
        0 <= point && point <= n && radius == bound + 1 &&
        MissileInput(xs, ys, x1, y1, x2, y2, n, bound) &&
        (forall (k : Z), 0 <= k && k <= bound =>
          0 <= Znth(k, buckets, 0) && Znth(k, buckets, 0) <= bound) &&
        MissileBuckets(xs, ys, x1, y1, x2, y2, point, bound, buckets) &&
        IntArray::full(x, n, xs) * IntArray::full(y, n, ys) *
        IntArray::full(bucket, bound + 1, buckets)
        by array_length
    */
    while (point < n) {
        int first = squared_distance(x[point], y[point], x1, y1);
        int second = squared_distance(x[point], y[point], x2, y2);
        /*@ Assert exists buckets,
            x == x@pre && y == y@pre && n == n@pre &&
            x1 == x1@pre && y1 == y1@pre && x2 == x2@pre && y2 == y2@pre &&
            bound == bound@pre && bucket == bucket@pre &&
            1 <= n && n <= 100000 && 0 <= bound && bound <= 8000000 &&
            -1000 <= x1 && x1 <= 1000 && -1000 <= y1 && y1 <= 1000 &&
            -1000 <= x2 && x2 <= 1000 && -1000 <= y2 && y2 <= 1000 &&
            0 <= point && point < n && radius == bound + 1 &&
            first == SquaredDistance(Znth(point, xs, 0), Znth(point, ys, 0), x1, y1) &&
            second == SquaredDistance(Znth(point, xs, 0), Znth(point, ys, 0), x2, y2) &&
            0 <= first && first <= bound && 0 <= second && second <= bound &&
            MissileInput(xs, ys, x1, y1, x2, y2, n, bound) &&
            (forall (k : Z), 0 <= k && k <= bound =>
              0 <= Znth(k, buckets, 0) && Znth(k, buckets, 0) <= bound) &&
            MissileBuckets(xs, ys, x1, y1, x2, y2, point, bound, buckets) &&
            IntArray::full(x, n, xs) * IntArray::full(y, n, ys) *
            IntArray::full(bucket, bound + 1, buckets)
            by array_length
        */
        if (second > bucket[first]) {
            bucket[first] = second;
        }
        point = point + 1;
    }
    int needed = 0;
    int answer = bound;
    radius = bound;
    /*@ Inv Assert exists buckets,
        x == x@pre && y == y@pre && n == n@pre &&
        x1 == x1@pre && y1 == y1@pre && x2 == x2@pre && y2 == y2@pre &&
        bound == bound@pre && bucket == bucket@pre &&
        1 <= n && n <= 100000 && 0 <= bound && bound <= 8000000 &&
        -1 <= radius && radius <= bound && point == n &&
        0 <= needed && needed <= bound && 0 <= answer && answer <= bound &&
        MissileInput(xs, ys, x1, y1, x2, y2, n, bound) &&
        (forall (k : Z), 0 <= k && k <= bound =>
          0 <= Znth(k, buckets, 0) && Znth(k, buckets, 0) <= bound) &&
        MissileBuckets(xs, ys, x1, y1, x2, y2, n, bound, buckets) &&
        MissileRemainingRadius(xs, ys, x1, y1, x2, y2, radius, needed) &&
        MissilePartialOptimum(xs, ys, x1, y1, x2, y2, radius + 1, bound, answer) &&
        IntArray::full(x, n, xs) * IntArray::full(y, n, ys) *
        IntArray::full(bucket, bound + 1, buckets)
        by array_length
    */
    while (radius >= 0) {
        int cost = radius + needed;
        if (cost < answer) {
            answer = cost;
        }
        if (bucket[radius] > needed) {
            needed = bucket[radius];
        }
        radius = radius - 1;
    }
    return answer /*@ by array_length */;
}
