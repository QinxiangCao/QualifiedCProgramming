/* The rooted tree is numbered in DFS preorder, root 0. A vertex's
   descendants (itself included) form [vertex, subtree_end[vertex]). */

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1041.P1041_lib */
/*@ Extern
    (PreorderTree : list Z -> list Z -> Z -> Prop)
    (Uncovered : list Z -> list Z -> Z -> Z -> Prop)
    (BestPrefix : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
    (BestFuture : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
    (MinimumInfectedCount : list Z -> list Z -> Z -> Z -> Prop)
*/

int p1041_max_saved(int *depth, int *subtree_end, int *cuts, int n, int level)
/*@ With (ds : list Z) (ends : list Z) (cs : list Z)
    Require 1 <= n && n <= 300 && 1 <= level && level <= n &&
      (forall (i: Z), (0 <= i && i < n) =>
        (0 <= ds[i] && ds[i] < n && i < ends[i] && ends[i] <= n)) &&
      (forall (j: Z), (1 <= j && j < level) =>
        (1 <= cs[j] && cs[j] < n && ds[cs[j]] == j)) &&
      PreorderTree(ds, ends, n) &&
      IntArray::full(depth, n, ds) * IntArray::full(subtree_end, n, ends) *
      IntArray::full(cuts, n, cs)
    Ensure 0 <= __return && __return <= n * (n - level) &&
      BestFuture(ds, ends, cs, n, level, __return) &&
      IntArray::full(depth, n, ds) * IntArray::full(subtree_end, n, ends) *
      IntArray::full(cuts, n, cs)
*/
{
    int best = 0;
    /*@ Inv Assert
        n == n@pre && depth == depth@pre && subtree_end == subtree_end@pre &&
        cuts == cuts@pre && level == level@pre &&
        1 <= n && n <= 300 && 1 <= level && level <= n &&
        1 <= vertex && vertex <= n && 0 <= best && best <= n * (n - level) &&
        (forall (i: Z), (0 <= i && i < n) =>
          (0 <= ds[i] && ds[i] < n && i < ends[i] && ends[i] <= n)) &&
        (forall (j: Z), (1 <= j && j < level) =>
          (1 <= cs[j] && cs[j] < n && ds[cs[j]] == j)) &&
        PreorderTree(ds, ends, n) && BestPrefix(ds, ends, cs, n, level, vertex, best) &&
        IntArray::full(depth, n, ds) * IntArray::full(subtree_end, n, ends) *
        IntArray::full(cuts, n, cs)
    */
    for (int vertex = 1; vertex < n; ++vertex) {
        if (depth[vertex] == level) {
            int covered = 0;
            /*@ Inv Assert
                n == n@pre && depth == depth@pre && subtree_end == subtree_end@pre &&
                cuts == cuts@pre && level == level@pre &&
                1 <= n && n <= 300 && 1 <= level && level < n &&
                1 <= vertex && vertex < n && ds[vertex] == level &&
                1 <= d && d <= level && 0 <= best && best <= n * (n - level) &&
                (forall (i: Z), (0 <= i && i < n) =>
                  (0 <= ds[i] && ds[i] < n && i < ends[i] && ends[i] <= n)) &&
                (forall (j: Z), (1 <= j && j < level) =>
                  (1 <= cs[j] && cs[j] < n && ds[cs[j]] == j)) &&
                0 <= covered && covered <= 1 &&
                (covered == 0 => Uncovered(ends, cs, d, vertex)) &&
                (covered == 1 => (! Uncovered(ends, cs, d, vertex))) &&
                PreorderTree(ds, ends, n) && BestPrefix(ds, ends, cs, n, level, vertex, best) &&
                IntArray::full(depth, n, ds) * IntArray::full(subtree_end, n, ends) *
                IntArray::full(cuts, n, cs)
            */
            for (int d = 1; d < level; ++d) {
                int cut = cuts[d];
                if (cut <= vertex && vertex < subtree_end[cut]) {
                    covered = 1;
                }
            }
            if (!covered) {
                int previous = cuts[level];
                cuts[level] = vertex;
                int saved = subtree_end[vertex] - vertex;
                saved += p1041_max_saved(depth, subtree_end, cuts, n, level + 1);
                cuts[level] = previous;
                if (saved > best) best = saved;
            }
        }
    }
    return best;
}

int P1041(int *depth, int *subtree_end, int *cuts, int n)
/*@ With (ds : list Z) (ends : list Z) (cs : list Z)
    Require 1 <= n && n <= 300 && ds[0] == 0 && ends[0] == n &&
      (forall (i: Z), (0 <= i && i < n) =>
        (0 <= ds[i] && ds[i] < n && i < ends[i] && ends[i] <= n)) &&
      PreorderTree(ds, ends, n) &&
      IntArray::full(depth, n, ds) * IntArray::full(subtree_end, n, ends) *
      IntArray::full(cuts, n, cs)
    Ensure MinimumInfectedCount(ds, ends, n, __return) &&
      IntArray::full(depth, n, ds) * IntArray::full(subtree_end, n, ends) *
      IntArray::full(cuts, n, cs)
*/
{
    return n - p1041_max_saved(depth, subtree_end, cuts, n, 1);
}
