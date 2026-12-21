/* Input/output indices are one-based. Column zero is unused. */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1040.P1040_lib */
/*@ Extern (ScoreTree :: *) */
/*@ Extern
    (IntervalTree : Z -> Z -> ScoreTree -> Prop)
    (TreeScore : list Z -> ScoreTree -> Z)
    (MaximumBinaryTreeScore : list Z -> Z -> Z -> list Z -> Prop)
    (MatrixGet : list (list Z) -> Z -> Z -> Z)
    (ChildScore : list (list Z) -> Z -> Z -> Z)
    (BuiltIntervals : list Z -> list (list Z) -> list (list Z) -> Z -> Z -> Z -> Prop)
    (RootPrefix : list Z -> list (list Z) -> Z -> Z -> Z -> Z -> Z -> Prop)
    (RootsInRange : list (list Z) -> Z -> Z -> Prop)
    (WrittenPreorder : list (list Z) -> list Z -> list Z -> Z -> Z -> Z -> Prop)
    (IntArray2::full : Z -> Z -> Z -> list (list Z) -> Assertion)
    (IntArray2::missing_i : Z -> Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
    (UIntArray2::full : Z -> Z -> Z -> list (list Z) -> Assertion)
    (UIntArray2::missing_i : Z -> Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
    (UIntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
*/

int p1040_preorder(int (*root)[30], int *order, int left, int right, int pos)
/*@ With (rs : list (list Z)) (old : list Z)
    Require 1 <= left && left <= right+1 && 0 <= right && right < 30 &&
        1 <= pos && pos + right - left + 1 <= 30 && RootsInRange(rs,left,right) && IntArray2::full(root,30,30,rs) * IntArray::full(order,30,old)
    Ensure exists (out : list Z),
        __return == pos + right - left + 1 &&
        WrittenPreorder(rs,old,out,left,right,pos) &&
        IntArray2::full(root,30,30,rs) * IntArray::full(order,30,out)
*/
{
    if (left > right) return pos;
    /*@ Assert root == root@pre && order == order@pre &&
        left == left@pre && right == right@pre && pos == pos@pre &&
        1 <= left && left <= right+1 && 0 <= right && right < 30 &&
        1 <= pos && pos + right - left + 1 <= 30 && RootsInRange(rs,left,right) && left <= right && IntArray::full(order,30,old) * IntArray2::missing_i(root,left,0,30,30,rs) *
             IntArray::missing_i(pointer_offset(root,left,int[30]),right,0,30,Znth(left,rs,nil)) *
             data_at(pointer_offset(pointer_offset(root,left,int[30]),right,int),int,MatrixGet(rs,left,right)) */
    int pivot = root[left][right];
    order[pos] = pivot;
    /*@ Assert exists (out : list Z),
        root == root@pre && order == order@pre &&
        left == left@pre && right == right@pre && pos == pos@pre &&
        1 <= left && left <= right+1 && 0 <= right && right < 30 &&
        1 <= pos && pos + right - left + 1 <= 30 && RootsInRange(rs,left,right) && left <= pivot && pivot <= right &&
        pivot == MatrixGet(rs,left,right) && out == replace_Znth(pos,pivot,old) &&
        IntArray2::full(root,30,30,rs) * IntArray::full(order,30,out) */
    int next = p1040_preorder(root, order, left, pivot - 1, pos + 1);
    return p1040_preorder(root, order, pivot + 1, right, next);
}

unsigned int P1040(int *weight, int n, unsigned int (*score)[30],
                   int (*root)[30], int *order)
/*@ With (ws : list Z) (ss : list (list Z)) (rs : list (list Z)) (os : list Z)
    Require 1 <= n && n < 30 && (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && UIntArray2::full(score,30,30,ss) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os)
    Ensure exists (scores : list (list Z)) (roots : list (list Z)) (out : list Z),
        MaximumBinaryTreeScore(ws,n,__return,sublist(1,n+1,out)) &&
        UIntArray2::full(score,30,30,scores) * IntArray2::full(root,30,30,roots) *
        IntArray::full(weight,30,ws) * IntArray::full(order,30,out)
*/
{
    /*@ Inv Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 1 <= i && i <= n+1 && BuiltIntervals(ws,ss,rs,n,1,i) && UIntArray2::full(score,30,30,ss) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
    for (int i = 1; i <= n; ++i) {
        /*@ Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 1 <= i && i <= n && BuiltIntervals(ws,ss,rs,n,1,i) &&
             UIntArray2::missing_i(score,i,0,30,30,ss) *
             UIntArray::missing_i(pointer_offset(score,i,unsigned int[30]),i,0,30,Znth(i,ss,nil)) *
             data_at(pointer_offset(pointer_offset(score,i,unsigned int[30]),i,unsigned int),unsigned int,MatrixGet(ss,i,i)) * IntArray2::missing_i(root,i,0,30,30,rs) *
             IntArray::missing_i(pointer_offset(root,i,int[30]),i,0,30,Znth(i,rs,nil)) *
             data_at(pointer_offset(pointer_offset(root,i,int[30]),i,int),int,MatrixGet(rs,i,i)) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
        score[i][i] = (unsigned int)weight[i];
        root[i][i] = i;
    }
    /*@ Inv Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n+1 && BuiltIntervals(ws,ss,rs,n,length,1) && UIntArray2::full(score,30,30,ss) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
    for (int length = 2; length <= n; ++length) {
        /*@ Inv Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n && 1 <= left && left <= n-length+2 && BuiltIntervals(ws,ss,rs,n,length,left) && UIntArray2::full(score,30,30,ss) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
        for (int left = 1; left + length - 1 <= n; ++left) {
            int right = left + length - 1;
            unsigned int best = 0;
            int best_root = left;
            /*@ Inv Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n && 1 <= left && left < right && right <= n &&
        right == left + length - 1 && left <= pivot && pivot <= right+1 && 0 <= best && best <= 4000000000 && RootPrefix(ws,ss,left,right,pivot,best,best_root) && BuiltIntervals(ws,ss,rs,n,length,left) && UIntArray2::full(score,30,30,ss) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
            for (int pivot = left; pivot <= right; ++pivot) {
                unsigned int left_score = 1;
                unsigned int right_score = 1;
                if (left < pivot) {
                    /*@ Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n && 1 <= left && left < right && right <= n &&
        right == left + length - 1 && 0 <= best && best <= 4000000000 && RootPrefix(ws,ss,left,right,pivot,best,best_root) && BuiltIntervals(ws,ss,rs,n,length,left) && left < pivot && pivot <= right && left_score == 1 && right_score == 1 &&
                         UIntArray2::missing_i(score,left,0,30,30,ss) *
             UIntArray::missing_i(pointer_offset(score,left,unsigned int[30]),pivot-1,0,30,Znth(left,ss,nil)) *
             data_at(pointer_offset(pointer_offset(score,left,unsigned int[30]),pivot-1,unsigned int),unsigned int,MatrixGet(ss,left,pivot-1)) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
                    left_score = score[left][pivot - 1];
                    /*@ Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n && 1 <= left && left < right && right <= n &&
        right == left + length - 1 && 0 <= best && best <= 4000000000 && RootPrefix(ws,ss,left,right,pivot,best,best_root) && BuiltIntervals(ws,ss,rs,n,length,left) && left < pivot && pivot <= right && right_score == 1 && left_score == ChildScore(ss,left,pivot-1) && UIntArray2::full(score,30,30,ss) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
                }
                if (pivot < right) {
                    /*@ Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n && 1 <= left && left < right && right <= n &&
        right == left + length - 1 && 0 <= best && best <= 4000000000 && RootPrefix(ws,ss,left,right,pivot,best,best_root) && BuiltIntervals(ws,ss,rs,n,length,left) && left <= pivot && pivot < right && right_score == 1 && left_score == ChildScore(ss,left,pivot-1) &&
                         UIntArray2::missing_i(score,pivot+1,0,30,30,ss) *
             UIntArray::missing_i(pointer_offset(score,pivot+1,unsigned int[30]),right,0,30,Znth(pivot+1,ss,nil)) *
             data_at(pointer_offset(pointer_offset(score,pivot+1,unsigned int[30]),right,unsigned int),unsigned int,MatrixGet(ss,pivot+1,right)) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
                    right_score = score[pivot + 1][right];
                    /*@ Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n && 1 <= left && left < right && right <= n &&
        right == left + length - 1 && 0 <= best && best <= 4000000000 && RootPrefix(ws,ss,left,right,pivot,best,best_root) && BuiltIntervals(ws,ss,rs,n,length,left) && left <= pivot && pivot < right && left_score == ChildScore(ss,left,pivot-1) && right_score == ChildScore(ss,pivot+1,right) && UIntArray2::full(score,30,30,ss) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
                }
                unsigned int candidate = left_score * right_score + (unsigned int)weight[pivot];
                if (candidate > best) {
                    best = candidate;
                    best_root = pivot;
                }
            }
            /*@ Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && 2 <= length && length <= n && 1 <= left && left < right && right <= n &&
        right == left + length - 1 && 0 <= best && best <= 4000000000 && RootPrefix(ws,ss,left,right,right+1,best,best_root) && BuiltIntervals(ws,ss,rs,n,length,left) &&
                 UIntArray2::missing_i(score,left,0,30,30,ss) *
             UIntArray::missing_i(pointer_offset(score,left,unsigned int[30]),right,0,30,Znth(left,ss,nil)) *
             data_at(pointer_offset(pointer_offset(score,left,unsigned int[30]),right,unsigned int),unsigned int,MatrixGet(ss,left,right)) * IntArray2::missing_i(root,left,0,30,30,rs) *
             IntArray::missing_i(pointer_offset(root,left,int[30]),right,0,30,Znth(left,rs,nil)) *
             data_at(pointer_offset(pointer_offset(root,left,int[30]),right,int),int,MatrixGet(rs,left,right)) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
            score[left][right] = best;
            root[left][right] = best_root;
        }
    }
    /*@ Assert exists (ss : list (list Z)) (rs : list (list Z)),
        n == n@pre && weight == weight@pre && score == score@pre && root == root@pre && order == order@pre && 1 <= n && n < 30 &&
        (forall (k: Z), (1 <= k && k <= n) => (1 <= Znth(k,ws,0) && Znth(k,ws,0) <= 99)) && (forall (t: ScoreTree), IntervalTree(1,n,t) => TreeScore(ws,t) <= 4000000000) && BuiltIntervals(ws,ss,rs,n,n+1,1) && UIntArray2::missing_i(score,1,0,30,30,ss) *
             UIntArray::missing_i(pointer_offset(score,1,unsigned int[30]),n,0,30,Znth(1,ss,nil)) *
             data_at(pointer_offset(pointer_offset(score,1,unsigned int[30]),n,unsigned int),unsigned int,MatrixGet(ss,1,n)) * IntArray2::full(root,30,30,rs) * IntArray::full(weight,30,ws) * IntArray::full(order,30,os) */
    p1040_preorder(root, order, 1, n, 1);
    return score[1][n];
}
