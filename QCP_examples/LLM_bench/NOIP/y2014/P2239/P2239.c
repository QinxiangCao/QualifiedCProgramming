/* NOIP 2014 junior: rank of one cell in the clockwise spiral. */
/*@ Extern
      (SpiralValue : list (list Z) -> Z -> Z -> Z)
      (SpiralMatrix : Z -> list (list Z) -> Prop)
      (SpiralRank : Z -> Z -> Z -> Z)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2239.spiral_revision_lib */
int spiral(int n, int i, int j)
/*@ Require 1 <= n && n <= 30000 &&
            1 <= i && i <= n && 1 <= j && j <= n && emp
    Ensure (exists (g : list (list Z)),
              SpiralMatrix(n, g) && __return == SpiralValue(g, i, j)) &&
           (forall (h : list (list Z)),
              SpiralMatrix(n, h) => __return == SpiralValue(h, i, j)) && emp
 */
{
    int side = n;
    int row = i;
    int col = j;
    int offset = 0;
    /*@ Inv Assert
          n == n@pre && i == i@pre && j == j@pre &&
          1 <= n && n <= 30000 &&
          1 <= side && side <= n &&
          1 <= row && row <= side && 1 <= col && col <= side &&
          0 <= offset && offset <= 900000000 &&
          offset + side * side == n * n &&
          (exists (g : list (list Z)), SpiralMatrix(n, g)) &&
          (forall (h : list (list Z)), SpiralMatrix(n, h) =>
            SpiralValue(h, i, j) == offset + SpiralRank(side, row, col)) && emp
     */
    while (row > 1 && col > 1 && row < side && col < side) {
        offset = offset + 4 * (side - 1);
        side = side - 2;
        row = row - 1;
        col = col - 1;
    }
    if (row == 1)
        return offset + col;
    if (col == side)
        return offset + side + row - 1;
    if (row == side)
        return offset + 3 * side - col - 1;
    return offset + 4 * side - row - 2;
}
