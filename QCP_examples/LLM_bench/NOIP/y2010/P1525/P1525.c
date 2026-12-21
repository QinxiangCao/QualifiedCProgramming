#include "../../../../verification/int_array_def.h"
/*@ Extern
    (PrisonForest : list Z -> list Z -> Prop)
    (PrisonSized : list Z -> list Z -> list Z -> Prop)
    (PrisonMerge : list Z -> list Z -> Z -> Z -> Z -> Prop)
    (PrisonClasses : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
    (PrisonFeasible : list Z -> list Z -> list Z -> Z -> Z -> Prop)
    (PrisonOptimum : list Z -> list Z -> list Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1525.prison_lib */
/* Contracts; */
void dsu_initialize(int *parent, int *size, int length)
/*@ With (oldp : list Z) (olds : list Z)
    Require 1 <= length && length <= 40000 &&
      IntArray::full(parent,length,oldp) * IntArray::full(size,length,olds)
    Ensure exists pl sl rl,
      PrisonSized(pl,sl,rl) &&
      (forall (x : Z), (0 <= x && x < length) => Znth(x,rl,0) == x) &&
      IntArray::full(parent,length,pl) * IntArray::full(size,length,sl)
 */
{
    int vertex = 0;
    /*@ Inv Assert exists pl sl,
      parent == parent@pre && size == size@pre && length == length@pre &&
      1 <= length && length <= 40000 && 0 <= vertex && vertex <= length &&
      (forall (x : Z), (0 <= x && x < vertex) =>
        Znth(x,pl,0) == x && Znth(x,sl,0) == 1) &&
      IntArray::full(parent,length,pl) * IntArray::full(size,length,sl)
      by array_length */
    while (vertex < length) {
        parent[vertex] = vertex;
        size[vertex] = 1;
        vertex = vertex + 1;
    }
}

int dsu_find(int *parent, int length, int vertex)
/*@ With (pl : list Z)
    Require 1 <= length && length <= 40000 && 0 <= vertex && vertex < length &&
      (exists rl, PrisonForest(pl,rl)) && IntArray::full(parent,length,pl)
    Ensure (forall (rl : list Z), PrisonForest(pl,rl) => __return == Znth(vertex,rl,0)) &&
      0 <= __return && __return < length &&
      Znth(__return,pl,0) == __return &&
      IntArray::full(parent,length,pl)
 */
{
    int current = vertex;
    int next = parent[current];
    /*@ Inv Assert exists rl,
      parent == parent@pre && length == length@pre && vertex == vertex@pre &&
      1 <= length && length <= 40000 && 0 <= vertex && vertex < length &&
      0 <= current && current < length && 0 <= next && next < length &&
      next == Znth(current,pl,0) && Znth(current,rl,0) == Znth(vertex,rl,0) &&
      PrisonForest(pl,rl) && IntArray::full(parent,length,pl)
      by array_length */
    while (next != current) {
        current = next;
        next = parent[current];
    }
    return current;
}

void dsu_unite(int *parent, int *size, int length, int u, int v)
/*@ With (pl : list Z) (sl : list Z)
    Require 1 <= length && length <= 40000 &&
      0 <= u && u < length && 0 <= v && v < length &&
      (exists rl, PrisonSized(pl,sl,rl)) &&
      IntArray::full(parent,length,pl) * IntArray::full(size,length,sl)
    Ensure exists pl1 sl1 rl1,
      PrisonSized(pl1,sl1,rl1) &&
      (forall (rl : list Z), PrisonSized(pl,sl,rl) => PrisonMerge(rl,rl1,length,u,v)) &&
      IntArray::full(parent,length,pl1) * IntArray::full(size,length,sl1)
 */
{
    int root_u = dsu_find(parent, length, u);
    int root_v = dsu_find(parent, length, v);
    if (root_u != root_v) {
        int size_u = size[root_u];
        int size_v = size[root_v];
        if (size_u < size_v) {
            parent[root_u] = root_v;
            size[root_v] = size_u + size_v;
        } else {
            parent[root_v] = root_u;
            size[root_u] = size_u + size_v;
        }
    }
}

int prison_feasible(int *left, int *right, int *weight, int n, int m,
                    int threshold, int *parent, int *size)
/*@ With (ll : list Z) (rr : list Z) (ww : list Z)
         (oldp : list Z) (olds : list Z)
    Require 1 <= n && n <= 20000 && 0 <= m && m <= 100000 &&
      0 <= threshold && threshold <= 1000000000 &&
      (forall (i : Z), (0 <= i && i < m) =>
        0 <= Znth(i,ll,0) && Znth(i,ll,0) < Znth(i,rr,0) &&
        Znth(i,rr,0) < n && 1 <= Znth(i,ww,0) && Znth(i,ww,0) <= 1000000000) &&
      IntArray::full(left,m,ll) * IntArray::full(right,m,rr) *
      IntArray::full(weight,m,ww) * IntArray::full(parent,2*n,oldp) *
      IntArray::full(size,2*n,olds)
    Ensure exists pl sl,
      0 <= __return && __return <= 1 &&
      (__return == 1 => PrisonFeasible(ll,rr,ww,n,threshold)) &&
      (__return == 0 => !PrisonFeasible(ll,rr,ww,n,threshold)) &&
      IntArray::full(left,m,ll) * IntArray::full(right,m,rr) *
      IntArray::full(weight,m,ww) * IntArray::full(parent,2*n,pl) *
      IntArray::full(size,2*n,sl)
 */
{
    int length = 2 * n;
    dsu_initialize(parent, size, length);
    int edge = 0;
    /*@ Inv Assert exists pl sl rl,
      left == left@pre && right == right@pre && weight == weight@pre &&
      n == n@pre && m == m@pre && threshold == threshold@pre &&
      parent == parent@pre && size == size@pre &&
      1 <= n && n <= 20000 && 0 <= m && m <= 100000 && length == 2*n &&
      0 <= threshold && threshold <= 1000000000 && 0 <= edge && edge <= m &&
      (forall (i : Z), (0 <= i && i < m) =>
        0 <= Znth(i,ll,0) && Znth(i,ll,0) < Znth(i,rr,0) &&
        Znth(i,rr,0) < n && 1 <= Znth(i,ww,0) && Znth(i,ww,0) <= 1000000000) &&
      PrisonSized(pl,sl,rl) && PrisonClasses(ll,rr,ww,rl,n,edge,threshold) &&
      IntArray::full(left,m,ll) * IntArray::full(right,m,rr) *
      IntArray::full(weight,m,ww) * IntArray::full(parent,length,pl) *
      IntArray::full(size,length,sl)
      by array_length */
    while (edge < m) {
        if (weight[edge] > threshold) {
            int u = left[edge];
            int v = right[edge];
            int root_u = dsu_find(parent, length, u);
            int root_v = dsu_find(parent, length, v);
            if (root_u == root_v) {
                return 0;
            }
            dsu_unite(parent, size, length, u, v + n);
            dsu_unite(parent, size, length, u + n, v);
        }
        edge = edge + 1;
    }
    return 1;
}

int prison_conflicts(int *left, int *right, int *weight, int n, int m,
                     int *parent, int *size)
/*@ With (ll : list Z) (rr : list Z) (ww : list Z)
         (oldp : list Z) (olds : list Z)
    Require 1 <= n && n <= 20000 && 0 <= m && m <= 100000 &&
      (forall (i : Z), (0 <= i && i < m) =>
        0 <= Znth(i,ll,0) && Znth(i,ll,0) < Znth(i,rr,0) &&
        Znth(i,rr,0) < n && 1 <= Znth(i,ww,0) && Znth(i,ww,0) <= 1000000000) &&
      (forall (i : Z) (j : Z), (0 <= i && i < j && j < m) =>
        Znth(i,ll,0) != Znth(j,ll,0) || Znth(i,rr,0) != Znth(j,rr,0)) &&
      IntArray::full(left,m,ll) * IntArray::full(right,m,rr) *
      IntArray::full(weight,m,ww) * IntArray::full(parent,2*n,oldp) *
      IntArray::full(size,2*n,olds)
    Ensure exists pl sl,
      PrisonOptimum(ll,rr,ww,n,__return) &&
      IntArray::full(left,m,ll) * IntArray::full(right,m,rr) *
      IntArray::full(weight,m,ww) * IntArray::full(parent,2*n,pl) *
      IntArray::full(size,2*n,sl)
 */
{
    int low = 0;
    int high = 1000000000;
    /*@ Inv Assert exists pl sl,
      left == left@pre && right == right@pre && weight == weight@pre &&
      n == n@pre && m == m@pre && parent == parent@pre && size == size@pre &&
      1 <= n && n <= 20000 && 0 <= m && m <= 100000 &&
      0 <= low && low <= high && high <= 1000000000 &&
      PrisonFeasible(ll,rr,ww,n,high) &&
      (forall (t : Z), (0 <= t && t < low) => !PrisonFeasible(ll,rr,ww,n,t)) &&
      (forall (i : Z), (0 <= i && i < m) =>
        0 <= Znth(i,ll,0) && Znth(i,ll,0) < Znth(i,rr,0) &&
        Znth(i,rr,0) < n && 1 <= Znth(i,ww,0) && Znth(i,ww,0) <= 1000000000) &&
      IntArray::full(left,m,ll) * IntArray::full(right,m,rr) *
      IntArray::full(weight,m,ww) * IntArray::full(parent,2*n,pl) *
      IntArray::full(size,2*n,sl)
      by array_length */
    while (low < high) {
        int middle = low + (high - low) / 2;
        int feasible = prison_feasible(left, right, weight, n, m,
                                       middle, parent, size);
        if (feasible != 0) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    return low;
}
