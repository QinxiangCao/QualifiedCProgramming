/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib */
/*@ Printing Lean Name MinimumRectangleCoverArea := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.Spec */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib */
/*@ Extern
 (MinimumRectangleCoverArea : list Z -> list Z -> Z -> Z -> Prop)
 (GroupBound : list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
 (GroupArea : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (GroupSeparated : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (GroupsArea : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (AssignmentEvaluation : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (AssignmentMinimum : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (Forall : {A} -> (A -> Prop) -> list A -> Prop)
 (Z::le : Z -> Z -> Prop)
 (Z::ge : Z -> Z -> Prop)
 (Z::gt : Z -> Z -> Prop)
*/
/* NOIP 2002 P1034: Rectangle Cover. */
/* Labels are caller-supplied scratch storage, restored on return. */

int p1034_bound(int *a, int *labels, int n, int len, int group, int lower)
/*@ With (coords : list Z) (tags : list Z)
 Require 1 <= n && n <= 50 && 0 <= len && len <= n &&
   0 <= group && group < 4 && 0 <= lower && lower <= 1 &&
   Forall(Z::le(0), coords) && Forall(Z::ge(500), coords) &&
   IntArray::full(a,n,coords) * IntArray::full(labels,n,tags)
 Ensure GroupBound(coords,tags,len,group,lower,__return) &&
   IntArray::full(a,n,coords) * IntArray::full(labels,n,tags)
*/
{
    int result;
    if (lower != 0) result = 501;
    else result = -1;
    int i = 0;
    /*@ Inv Assert
      a == a@pre && labels == labels@pre && n == n@pre && len == len@pre &&
      group == group@pre && lower == lower@pre &&
      1 <= n && n <= 50 && 0 <= len && len <= n && 0 <= i && i <= len &&
      0 <= group && group < 4 && 0 <= lower && lower <= 1 &&
      -1 <= result && result <= 501 &&
      (lower == 1 => 0 <= result) && (lower == 0 => result <= 500) &&
      GroupBound(coords,tags,i,group,lower,result) &&
      Forall(Z::le(0),coords) && Forall(Z::ge(500),coords) &&
      IntArray::full(a,n,coords) * IntArray::full(labels,n,tags)
    */
    while (i < len) {
        if (labels[i] == group) {
            int value = a[i];
            if (lower != 0) {
                if (value < result) result = value;
            } else {
                if (result < value) result = value;
            }
        }
        i = i + 1;
    }
    return result;
}

/* A value of 250001 denotes intersecting closed bounding rectangles. */
int p1034_evaluate(int *x, int *y, int *labels, int n, int len, int k)
/*@ With (xs : list Z) (ys : list Z) (tags : list Z)
 Require 1 <= n && n <= 50 && 0 <= len && len <= n && 1 <= k && k <= 4 &&
   Forall(Z::le(0),xs) && Forall(Z::ge(500),xs) &&
   Forall(Z::le(0),ys) && Forall(Z::ge(500),ys) &&
   IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
 Ensure AssignmentEvaluation(xs,ys,tags,len,k,__return) &&
   IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
*/
{
    int area = 0;
    int g = 0;
    /*@ Inv Assert
      x == x@pre && y == y@pre && labels == labels@pre &&
      n == n@pre && len == len@pre && k == k@pre &&
      1 <= n && n <= 50 && 0 <= len && len <= n && 1 <= k && k <= 4 &&
      0 <= g && g <= k && 0 <= area && area <= 250000 * g &&
      GroupsArea(xs,ys,tags,len,g,area) &&
      (forall (u:Z) (v:Z), (0 <= v && v < u && u < g) => GroupSeparated(xs,ys,tags,len,u,v)) &&
      Forall(Z::le(0),xs) && Forall(Z::ge(500),xs) &&
      Forall(Z::le(0),ys) && Forall(Z::ge(500),ys) &&
      IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
    */
    while (g < k) {
        int lx = p1034_bound(x, labels, n, len, g, 1);
        int rx = p1034_bound(x, labels, n, len, g, 0);
        int ly = p1034_bound(y, labels, n, len, g, 1);
        int ty = p1034_bound(y, labels, n, len, g, 0);
        if (lx <= rx) {
            int h = 0;
            /*@ Inv Assert
              x == x@pre && y == y@pre && labels == labels@pre &&
              n == n@pre && len == len@pre && k == k@pre &&
              1 <= n && n <= 50 && 0 <= len && len <= n && 1 <= k && k <= 4 &&
              0 <= g && g < k && 0 <= h && h <= g && 0 <= area && area <= 250000 * g &&
              GroupsArea(xs,ys,tags,len,g,area) &&
              (forall (u:Z) (v:Z), (0 <= v && v < u && u < g) => GroupSeparated(xs,ys,tags,len,u,v)) &&
              (forall (v:Z), (0 <= v && v < h) => GroupSeparated(xs,ys,tags,len,g,v)) &&
              GroupBound(xs,tags,len,g,1,lx) && GroupBound(xs,tags,len,g,0,rx) &&
              GroupBound(ys,tags,len,g,1,ly) && GroupBound(ys,tags,len,g,0,ty) &&
              0 <= lx && lx <= rx && rx <= 500 && 0 <= ly && ly <= 501 && -1 <= ty && ty <= 500 &&
              Forall(Z::le(0),xs) && Forall(Z::ge(500),xs) &&
              Forall(Z::le(0),ys) && Forall(Z::ge(500),ys) &&
              IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
            */
            while (h < g) {
                int hlx = p1034_bound(x, labels, n, len, h, 1);
                int hrx = p1034_bound(x, labels, n, len, h, 0);
                int hby = p1034_bound(y, labels, n, len, h, 1);
                int hty = p1034_bound(y, labels, n, len, h, 0);
                if (hlx <= hrx && lx <= hrx && hlx <= rx && ly <= hty && hby <= ty) {
                    return 250001;
                }
                h = h + 1;
            }
            area = area + (rx - lx) * (ty - ly);
        }
        g = g + 1;
    }
    return area;
}

/* Search all assignments extending labels[0..pos), with area pruning. */
int p1034_search(int *x, int *y, int *labels, int n, int k, int pos, int best)
/*@ With (xs : list Z) (ys : list Z) (tags : list Z)
 Require 1 <= n && n <= 50 && 1 <= k && k <= 4 && 0 <= pos && pos <= n &&
   0 <= best && best <= 250001 &&
   Forall(Z::le(0),xs) && Forall(Z::ge(500),xs) &&
   Forall(Z::le(0),ys) && Forall(Z::ge(500),ys) &&
   Forall(Z::le(0),sublist(0,pos,tags)) && Forall(Z::gt(k),sublist(0,pos,tags)) &&
   IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
 Ensure AssignmentMinimum(xs,ys,tags,pos,k,k,best@pre,__return) &&
   IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
*/
{
    if (pos == n) {
        int value = p1034_evaluate(x, y, labels, n, n, k);
        if (value < best) return value;
        return best;
    }
    int saved = labels[pos];
    int group = 0;
    /*@ Inv Assert
      x == x@pre && y == y@pre && labels == labels@pre &&
      n == n@pre && k == k@pre && pos == pos@pre &&
      1 <= n && n <= 50 && 1 <= k && k <= 4 && 0 <= pos && pos < n &&
      0 <= group && group <= k && saved == Znth(pos,tags,0) &&
      0 <= best && best <= best@pre && best@pre <= 250001 &&
      AssignmentMinimum(xs,ys,tags,pos,k,group,best@pre,best) &&
      Forall(Z::le(0),xs) && Forall(Z::ge(500),xs) &&
      Forall(Z::le(0),ys) && Forall(Z::ge(500),ys) &&
      Forall(Z::le(0),sublist(0,pos,tags)) && Forall(Z::gt(k),sublist(0,pos,tags)) &&
      IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
    */
    while (group < k) {
        labels[pos] = group;
        int lower = p1034_evaluate(x, y, labels, n, pos + 1, k);
        if (lower < best) {
            best = p1034_search(x, y, labels, n, k, pos + 1, best);
        }
        labels[pos] = saved;
        group = group + 1;
    }
    return best;
}

int P1034(int *x, int *y, int *labels, int n, int k)
/*@ With (xs : list Z) (ys : list Z) (tags : list Z)
 Require 1 <= n && n <= 50 && 1 <= k && k <= 4 &&
   Forall(Z::le(0),xs) && Forall(Z::ge(500),xs) &&
   Forall(Z::le(0),ys) && Forall(Z::ge(500),ys) &&
   IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
 Ensure MinimumRectangleCoverArea(xs,ys,k,__return) &&
   IntArray::full(x,n,xs) * IntArray::full(y,n,ys) * IntArray::full(labels,n,tags)
*/
{
    return p1034_search(x, y, labels, n, k, 0, 250001);
}
