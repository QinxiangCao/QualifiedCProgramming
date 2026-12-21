#include "array2_def.h"

#define TREE_CAPACITY 300
#define NO_TREE_EDGE 1000000

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1099.P1099_lib */
/*@ Extern
    (TreeCell : list (list Z) -> Z -> Z -> Z)
    (TreeEdgeTable : Z -> list (list Z) -> (Z -> Z -> Z) -> (Z -> Z -> Z -> Prop) -> Prop)
    (TreeMetric : Z -> (Z -> Z -> Z) -> Prop)
    (TreeDistanceProgress : list (list Z) -> (Z -> Z -> Z) -> (Z -> Z -> Z -> Prop) ->
         Z -> Z -> Z -> Z -> Prop)
    (TreeDiameterProgress : (Z -> Z -> Z) -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (TreeDiameter : (Z -> Z -> Z) -> Z -> Z -> Prop)
    (TreeSubpath : (Z -> Z -> Z) -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (TreeEccentricityProgress : (Z -> Z -> Z) -> Z -> Z -> Z -> Z -> Prop)
    (TreeCoreProgress : (Z -> Z -> Z) -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (TreeCoreResult : (Z -> Z -> Z) -> Z -> Z -> Z -> Prop)
    (MinimumTreeCoreEccentricity : list (list Z) -> Z -> Z -> Z -> Prop)
*/


static void compute_tree_distances(int node_count,
                                   int distances[TREE_CAPACITY][TREE_CAPACITY])
/*@ With (edges : list (list Z))
    Require exists (metric : Z -> Z -> Z) (interior : Z -> Z -> Z -> Prop),
      2 <= node_count && node_count <= TREE_CAPACITY &&
      TreeEdgeTable(node_count, edges, metric, interior) && TreeMetric(node_count, metric) &&
      (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
        (0 <= edges[r][c] && edges[r][c] <= NO_TREE_EDGE)) &&
      IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, edges)
    Ensure exists (finished : list (list Z)) (routes : Z -> Z -> Z -> Prop),
      TreeEdgeTable(node_count, edges, TreeCell(finished), routes) &&
      TreeMetric(node_count, TreeCell(finished)) &&
      (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
        (0 <= finished[r][c] && finished[r][c] <= NO_TREE_EDGE)) &&
      IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
*/
{
    /*@ Inv Assert exists (partial : list (list Z)) (metric : Z -> Z -> Z) (interior : Z -> Z -> Z -> Prop),
        node_count == node_count@pre && distances == distances@pre &&
        2 <= node_count && node_count <= TREE_CAPACITY && 0 <= via && via <= node_count &&
        TreeEdgeTable(node_count, edges, metric, interior) && TreeMetric(node_count, metric) &&
        TreeDistanceProgress(partial, metric, interior, node_count, via, 0, 0) &&
        (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
            (0 <= partial[r][c] && partial[r][c] <= NO_TREE_EDGE)) &&
        IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, partial)
    */
    for (int via = 0; via < node_count; ++via) {
        /*@ Inv Assert exists (partial : list (list Z)) (metric : Z -> Z -> Z) (interior : Z -> Z -> Z -> Prop),
            node_count == node_count@pre && distances == distances@pre &&
            2 <= node_count && node_count <= TREE_CAPACITY && 0 <= via && via < node_count && 0 <= source_node && source_node <= node_count &&
            TreeEdgeTable(node_count, edges, metric, interior) && TreeMetric(node_count, metric) &&
            TreeDistanceProgress(partial, metric, interior, node_count, via, source_node, 0) &&
            (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
                (0 <= partial[r][c] && partial[r][c] <= NO_TREE_EDGE)) &&
            IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, partial)
        */
        for (int source_node = 0; source_node < node_count; ++source_node) {
            /*@ Inv Assert exists (partial : list (list Z)) (metric : Z -> Z -> Z) (interior : Z -> Z -> Z -> Prop),
                node_count == node_count@pre && distances == distances@pre &&
                2 <= node_count && node_count <= TREE_CAPACITY && 0 <= via && via < node_count && 0 <= source_node && source_node < node_count && 0 <= target_node && target_node <= node_count &&
                TreeEdgeTable(node_count, edges, metric, interior) && TreeMetric(node_count, metric) &&
                TreeDistanceProgress(partial, metric, interior, node_count, via, source_node, target_node) &&
                (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
                    (0 <= partial[r][c] && partial[r][c] <= NO_TREE_EDGE)) &&
                IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, partial)
            */
            for (int target_node = 0; target_node < node_count; ++target_node) {
                int candidate = distances[source_node][via] + distances[via][target_node];
                if (candidate < distances[source_node][target_node]) {
                    distances[source_node][target_node] = candidate;
                }
            }
        }
    }
}

static int find_tree_core(int node_count, int length_limit,
                          const int distances[TREE_CAPACITY][TREE_CAPACITY])
/*@ With (finished : list (list Z))
    Require 2 <= node_count && node_count <= TREE_CAPACITY && 0 <= length_limit && length_limit <= 1000 &&
      TreeMetric(node_count, TreeCell(finished)) &&

      (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
        (0 <= finished[r][c] && finished[r][c] <= NO_TREE_EDGE)) &&
      IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
    Ensure TreeCoreResult(TreeCell(finished), node_count, length_limit, __return) &&
      IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
*/
{
    int diameter_start = 0;
    int diameter_end = 0;
    int diameter_length = 0;
    /*@ Inv Assert
        node_count == node_count@pre && distances == distances@pre && length_limit == length_limit@pre &&
        2 <= node_count && node_count <= TREE_CAPACITY && 0 <= length_limit && length_limit <= 1000 &&
        TreeMetric(node_count, TreeCell(finished)) &&
        (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
            (0 <= finished[r][c] && finished[r][c] <= NO_TREE_EDGE)) &&
        0 <= source_node && source_node <= node_count && 0 <= diameter_start && diameter_start < node_count &&
        0 <= diameter_end && diameter_end < node_count &&
        0 <= diameter_length && diameter_length <= NO_TREE_EDGE &&
        TreeDiameterProgress(TreeCell(finished), node_count, source_node, 0,
           diameter_start, diameter_end, diameter_length) &&
        IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
    */
    for (int source_node = 0; source_node < node_count; ++source_node) {
        /*@ Inv Assert
            node_count == node_count@pre && distances == distances@pre && length_limit == length_limit@pre &&
            2 <= node_count && node_count <= TREE_CAPACITY && 0 <= length_limit && length_limit <= 1000 &&
            TreeMetric(node_count, TreeCell(finished)) &&
            (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
                (0 <= finished[r][c] && finished[r][c] <= NO_TREE_EDGE)) &&
            0 <= source_node && source_node < node_count && 0 <= target_node && target_node <= node_count && 0 <= diameter_start && diameter_start < node_count &&
            0 <= diameter_end && diameter_end < node_count &&
            0 <= diameter_length && diameter_length <= NO_TREE_EDGE &&
            TreeDiameterProgress(TreeCell(finished), node_count, source_node, target_node,
               diameter_start, diameter_end, diameter_length) &&
            IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
        */
        for (int target_node = 0; target_node < node_count; ++target_node) {
            if (distances[source_node][target_node] > diameter_length) {
                diameter_start = source_node;
                diameter_end = target_node;
                diameter_length = distances[source_node][target_node];
            }
        }
    }

    int best = diameter_length;
    /*@ Inv Assert
        node_count == node_count@pre && distances == distances@pre && length_limit == length_limit@pre &&
        2 <= node_count && node_count <= TREE_CAPACITY && 0 <= length_limit && length_limit <= 1000 &&
        TreeMetric(node_count, TreeCell(finished)) &&
        (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
            (0 <= finished[r][c] && finished[r][c] <= NO_TREE_EDGE)) &&
        0 <= start && start <= node_count && 0 <= diameter_start && diameter_start < node_count &&
        0 <= diameter_end && diameter_end < node_count &&
        0 <= diameter_length && diameter_length <= NO_TREE_EDGE &&
        diameter_length == TreeCell(finished, diameter_start, diameter_end) &&
        TreeDiameter(TreeCell(finished), node_count, diameter_length) &&
        0 <= best && best <= diameter_length &&
        TreeCoreProgress(TreeCell(finished), node_count, length_limit, diameter_start, diameter_end,
           diameter_length, start, 0, best) &&
        IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
    */
    for (int start = 0; start < node_count; ++start) {
        /*@ Inv Assert
            node_count == node_count@pre && distances == distances@pre && length_limit == length_limit@pre &&
            2 <= node_count && node_count <= TREE_CAPACITY && 0 <= length_limit && length_limit <= 1000 &&
            TreeMetric(node_count, TreeCell(finished)) &&
            (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
                (0 <= finished[r][c] && finished[r][c] <= NO_TREE_EDGE)) &&
            0 <= start && start < node_count && 0 <= end && end <= node_count && 0 <= diameter_start && diameter_start < node_count &&
            0 <= diameter_end && diameter_end < node_count &&
            0 <= diameter_length && diameter_length <= NO_TREE_EDGE &&
            diameter_length == TreeCell(finished, diameter_start, diameter_end) &&
            TreeDiameter(TreeCell(finished), node_count, diameter_length) &&
            0 <= best && best <= diameter_length &&
            TreeCoreProgress(TreeCell(finished), node_count, length_limit, diameter_start, diameter_end,
               diameter_length, start, end, best) &&
            IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
        */
        for (int end = 0; end < node_count; ++end) {
            int length = distances[start][end];
            if (length <= length_limit &&
                distances[diameter_start][start] + length +
                    distances[end][diameter_end] == diameter_length) {
                int eccentricity = 0;
                /*@ Inv Assert
                    node_count == node_count@pre && distances == distances@pre && length_limit == length_limit@pre &&
                    2 <= node_count && node_count <= TREE_CAPACITY && 0 <= length_limit && length_limit <= 1000 &&
                    TreeMetric(node_count, TreeCell(finished)) &&
                    (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
                        (0 <= finished[r][c] && finished[r][c] <= NO_TREE_EDGE)) &&
                    0 <= start && start < node_count && 0 <= end && end < node_count &&
                    0 <= node && node <= node_count && 0 <= diameter_start && diameter_start < node_count &&
                    0 <= diameter_end && diameter_end < node_count &&
                    0 <= diameter_length && diameter_length <= NO_TREE_EDGE &&
                    diameter_length == TreeCell(finished, diameter_start, diameter_end) &&
                    TreeDiameter(TreeCell(finished), node_count, diameter_length) &&
                    0 <= best && best <= diameter_length &&
                    TreeCoreProgress(TreeCell(finished), node_count, length_limit, diameter_start, diameter_end,
                       diameter_length, start, end, best) &&
                    length == TreeCell(finished, start, end) && 0 <= length && length <= length_limit &&
                    TreeSubpath(TreeCell(finished), length_limit, diameter_start, diameter_end, diameter_length, start, end) &&
                    TreeEccentricityProgress(TreeCell(finished), start, end, node, eccentricity) &&
                    0 <= eccentricity && eccentricity <= NO_TREE_EDGE &&
                    IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
                */
                for (int node = 0; node < node_count; ++node) {
                    int distance = (distances[node][start] +
                                    distances[node][end] - length) / 2;
                    if (distance > eccentricity) {
                        eccentricity = distance;
                    }
                }
                if (eccentricity < best) {
                    best = eccentricity;
                }
            }
        }
    }
    return best;
}

int minimum_tree_core_eccentricity(int node_count, int length_limit,
                                   int distances[TREE_CAPACITY][TREE_CAPACITY])
/*@ With (edges : list (list Z)) (metric : Z -> Z -> Z)
         (interior : Z -> Z -> Z -> Prop)
    Require 2 <= node_count && node_count <= TREE_CAPACITY && 0 <= length_limit && length_limit <= 1000 &&
      TreeEdgeTable(node_count, edges, metric, interior) && TreeMetric(node_count, metric) &&
      (forall (r : Z) (c : Z), (0 <= r && r < node_count && 0 <= c && c < node_count) =>
        (0 <= edges[r][c] && edges[r][c] <= NO_TREE_EDGE)) &&
      IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, edges)
    Ensure exists (finished : list (list Z)),
      MinimumTreeCoreEccentricity(edges, node_count, length_limit, __return) &&
      IntArray2::full(distances, TREE_CAPACITY, TREE_CAPACITY, finished)
*/
{
    compute_tree_distances(node_count, distances);
    return find_tree_core(node_count, length_limit, distances);
}
