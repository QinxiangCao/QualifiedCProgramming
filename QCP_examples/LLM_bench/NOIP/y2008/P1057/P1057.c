/* NOIP 2008 Junior P1057; zero-based positions on a circle. */
/*@ Extern (BallCount : Z -> Z -> Z -> Z) (Zpow : Z -> Z -> Z) */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1057.ballgame_lib */
/* Function contract boundary; */
int ball_game(int n, int m, int *current, int *next)
/*@ Require 3 <= n && n <= 30 && 1 <= m && m <= 30 &&
      IntArray::undef_full(current,n) * IntArray::undef_full(next,n)
    Ensure exists a,
      __return == BallCount(n,m,0) &&
      IntArray::full(current,n,a) * IntArray::undef_full(next,n)
*/
{
    int i = 0;
    /*@ Inv Assert exists a,
      n == n@pre && m == m@pre && current == current@pre && next == next@pre &&
      3 <= n && n <= 30 && 1 <= m && m <= 30 && 0 <= i && i <= n &&
      Zlength(a) == i &&
      (forall (k: Z), 0 <= k && k < i => Znth(k,a,0) == BallCount(n,0,k)) &&
      IntArray::seg(current,0,i,a) * IntArray::undef_seg(current,i,n) *
      IntArray::undef_full(next,n) by array_length
    */
    while (i < n) {
        if (i == 0) current[i] = 1;
        else current[i] = 0;
        i = i + 1;
    }
    int step = 0;
    /*@ Inv Assert exists a,
      n == n@pre && m == m@pre && current == current@pre && next == next@pre &&
      3 <= n && n <= 30 && 1 <= m && m <= 30 && 0 <= step && step <= m && i == n &&
      Zlength(a) == n &&
      (forall (k: Z), 0 <= k && k < n =>
        Znth(k,a,0) == BallCount(n,step,k) &&
        0 <= Znth(k,a,0) && Znth(k,a,0) <= Zpow(2,step)) &&
      IntArray::full(current,n,a) * IntArray::undef_full(next,n) by array_length
    */
    while (step < m) {
        i = 0;
        /*@ Inv Assert exists a b,
          n == n@pre && m == m@pre && current == current@pre && next == next@pre &&
          3 <= n && n <= 30 && 1 <= m && m <= 30 &&
          0 <= step && step < m && 0 <= i && i <= n &&
          Zlength(a) == n && Zlength(b) == i &&
          (forall (k: Z), 0 <= k && k < n =>
            Znth(k,a,0) == BallCount(n,step,k) &&
            0 <= Znth(k,a,0) && Znth(k,a,0) <= Zpow(2,step)) &&
          (forall (k: Z), 0 <= k && k < i =>
            Znth(k,b,0) == BallCount(n,step+1,k) &&
            0 <= Znth(k,b,0) && Znth(k,b,0) <= Zpow(2,step+1)) &&
          IntArray::full(current,n,a) * IntArray::seg(next,0,i,b) *
          IntArray::undef_seg(next,i,n) by array_length
        */
        while (i < n) {
            int left;
            int right;
            if (i == 0) left = n - 1;
            else left = i - 1;
            if (i == n - 1) right = 0;
            else right = i + 1;
            next[i] = current[left] + current[right];
            i = i + 1;
        }
        i = 0;
        /*@ Inv Assert exists a b,
          n == n@pre && m == m@pre && current == current@pre && next == next@pre &&
          3 <= n && n <= 30 && 1 <= m && m <= 30 &&
          0 <= step && step < m && 0 <= i && i <= n &&
          Zlength(a) == n && Zlength(b) == n &&
          (forall (k: Z), 0 <= k && k < n =>
            Znth(k,b,0) == BallCount(n,step+1,k) &&
            0 <= Znth(k,b,0) && Znth(k,b,0) <= Zpow(2,step+1)) &&
          (forall (k: Z), 0 <= k && k < i => Znth(k,a,0) == Znth(k,b,0)) &&
          IntArray::full(current,n,a) * IntArray::full(next,n,b) by array_length
        */
        while (i < n) {
            current[i] = next[i];
            i = i + 1;
        }
        step = step + 1;
    }
    return current[0] /*@ by array_length */;
}
