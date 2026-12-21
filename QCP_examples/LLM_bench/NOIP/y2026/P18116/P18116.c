/*@ Extern
  (Zlength : {A} -> list A -> Z)
  (Znth : {A} -> Z -> list A -> A -> A)
  (replace_Znth : {A} -> Z -> A -> list A -> list A)
  (sublist : {A} -> Z -> Z -> list A -> list A)
  (sum : list Z -> Z)
  (mono_inc : list Z -> Prop)
  (IntArray::full : Z -> Z -> list Z -> Assertion)
  (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
  (Int64Array::full : Z -> Z -> list Z -> Assertion)
  (Int64Array::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
  (DungeonSums : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
  (RightGreater : list Z -> list Z -> Z -> Z -> Z -> Prop)
  (LeftGreater : list Z -> list Z -> Z -> Z -> Z -> Prop)
  (RightSkyline : list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (LeftSkyline : list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (AttackMaximum : list Z -> Z -> Z -> Prop)
  (DungeonTables : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
  (BraveResult : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (ClearedInterval : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18116.brave_lib */
/*@ include strategies "int_array.strategies" */

int prepare_dungeon(int n, int *attack, long long *prefix,
                    long long *right_requirement, long long *left_requirement,
                    int *next_right, int *next_left, int *stack)
/*@ With (a p0 rq0 lq0 nr0 nl0 st0 : list Z)
    Require 1 <= n && n <= 500000 &&
      Zlength(a) == n+2 && Zlength(p0) == n+2 && Zlength(rq0) == n+2 && Zlength(lq0) == n+2 &&
      Zlength(nr0) == n+2 && Zlength(nl0) == n+2 && Zlength(st0) == n+2 &&
      (forall k, 1 <= k && k <= n => 1 <= Znth(k,a,0) && Znth(k,a,0) <= 1000000000) &&
      IntArray::full(attack, n+2, a) *
      Int64Array::full(prefix, n+2, p0) *
      Int64Array::full(right_requirement, n+2, rq0) *
      Int64Array::full(left_requirement, n+2, lq0) *
      IntArray::full(next_right, n+2, nr0) *
      IntArray::full(next_left, n+2, nl0) *
      IntArray::full(stack, n+2, st0)
    Ensure exists p rq lq nr nl st,
      DungeonTables(a,p,rq,lq,nr,nl,n,__return) &&
      1 <= __return && __return <= 1000000000 &&
      IntArray::full(attack, n+2, a) *
      Int64Array::full(prefix, n+2, p) *
      Int64Array::full(right_requirement, n+2, rq) *
      Int64Array::full(left_requirement, n+2, lq) *
      IntArray::full(next_right, n+2, nr) *
      IntArray::full(next_left, n+2, nl) *
      IntArray::full(stack, n+2, st)
*/
{
    prefix[0] = 0;
    int maximum_attack = 0;
    int i = 1;
    /*@ Inv Assert exists p rq lq,
      n == n@pre && attack == attack@pre && prefix == prefix@pre &&
      right_requirement == right_requirement@pre && left_requirement == left_requirement@pre &&
      next_right == next_right@pre && next_left == next_left@pre && stack == stack@pre &&
      1 <= n && n <= 500000 && 1 <= i && i <= n+1 &&
      0 <= maximum_attack && maximum_attack <= 1000000000 &&
      DungeonSums(a,p,rq,lq,n,i) && AttackMaximum(a,i,maximum_attack) &&
      Zlength(a) == n+2 && Zlength(p0) == n+2 && Zlength(rq0) == n+2 && Zlength(lq0) == n+2 &&
      Zlength(nr0) == n+2 && Zlength(nl0) == n+2 && Zlength(st0) == n+2 &&
      IntArray::full(attack, n+2, a) *
      Int64Array::full(prefix, n+2, p) *
      Int64Array::full(right_requirement, n+2, rq) *
      Int64Array::full(left_requirement, n+2, lq) *
      IntArray::full(next_right, n+2, nr0) *
      IntArray::full(next_left, n+2, nl0) *
      IntArray::full(stack, n+2, st0)
    */
    while (i <= n) {
        prefix[i] = prefix[i - 1] + attack[i];
        right_requirement[i] = attack[i] - prefix[i - 1];
        left_requirement[i] = attack[i] + prefix[i];
        if (attack[i] > maximum_attack) {
            maximum_attack = attack[i];
        }
        i = i + 1;
    }
    int top = 0;
    i = n;
    /*@ Inv Assert exists p rq lq nr nl st,
      n == n@pre && attack == attack@pre && prefix == prefix@pre &&
      right_requirement == right_requirement@pre && left_requirement == left_requirement@pre &&
      next_right == next_right@pre && next_left == next_left@pre && stack == stack@pre &&
      1 <= n && n <= 500000 && 0 <= i && i <= n && 0 <= top && top <= n-i &&
      DungeonSums(a,p,rq,lq,n,n+1) && AttackMaximum(a,n+1,maximum_attack) &&
      1 <= maximum_attack && maximum_attack <= 1000000000 &&
      Zlength(a) == n+2 && Zlength(p) == n+2 && Zlength(rq) == n+2 && Zlength(lq) == n+2 &&
      Zlength(nr) == n+2 && Zlength(nl) == n+2 && Zlength(st) == n+2 && Zlength(p0) == n+2 &&
      Zlength(rq0) == n+2 && Zlength(lq0) == n+2 && Zlength(nr0) == n+2 && Zlength(nl0) == n+2 &&
      Zlength(st0) == n+2 &&
      RightGreater(rq,nr,n,i+1,n) && RightSkyline(rq,st,n,i,top,-1000000000000000) &&
      (0 < top => 1 <= Znth(top-1,st,0) && Znth(top-1,st,0) <= n) &&
      IntArray::full(attack, n+2, a) *
      Int64Array::full(prefix, n+2, p) *
      Int64Array::full(right_requirement, n+2, rq) *
      Int64Array::full(left_requirement, n+2, lq) *
      IntArray::full(next_right, n+2, nr) *
      IntArray::full(next_left, n+2, nl) *
      IntArray::full(stack, n+2, st)
    */
    while (i >= 1) {
        /*@ Inv Assert exists p rq lq nr nl st,
          n == n@pre && attack == attack@pre && prefix == prefix@pre &&
          right_requirement == right_requirement@pre && left_requirement == left_requirement@pre &&
          next_right == next_right@pre && next_left == next_left@pre && stack == stack@pre &&
          1 <= n && n <= 500000 && 1 <= i && i <= n && 0 <= top && top <= n-i &&
          DungeonSums(a,p,rq,lq,n,n+1) && AttackMaximum(a,n+1,maximum_attack) &&
          1 <= maximum_attack && maximum_attack <= 1000000000 &&
          Zlength(a) == n+2 && Zlength(p) == n+2 && Zlength(rq) == n+2 && Zlength(lq) == n+2 &&
          Zlength(nr) == n+2 && Zlength(nl) == n+2 && Zlength(st) == n+2 && Zlength(p0) == n+2 &&
          Zlength(rq0) == n+2 && Zlength(lq0) == n+2 && Zlength(nr0) == n+2 &&
          Zlength(nl0) == n+2 && Zlength(st0) == n+2 &&
          RightGreater(rq,nr,n,i+1,n) && RightSkyline(rq,st,n,i,top,Znth(i,rq,0)) &&
          (0 < top => 1 <= Znth(top-1,st,0) && Znth(top-1,st,0) <= n) &&
          IntArray::full(attack, n+2, a) *
          Int64Array::full(prefix, n+2, p) *
          Int64Array::full(right_requirement, n+2, rq) *
          Int64Array::full(left_requirement, n+2, lq) *
          IntArray::full(next_right, n+2, nr) *
          IntArray::full(next_left, n+2, nl) *
          IntArray::full(stack, n+2, st)
        */
        while (top && right_requirement[stack[top - 1]] <= right_requirement[i]) {
            top = top - 1;
        }
        next_right[i] = top ? stack[top - 1] : n + 1;
        stack[top] = i;
        top = top + 1;
        i = i - 1;
    }
    top = 0;
    i = 1;
    /*@ Inv Assert exists p rq lq nr nl st,
      n == n@pre && attack == attack@pre && prefix == prefix@pre &&
      right_requirement == right_requirement@pre && left_requirement == left_requirement@pre &&
      next_right == next_right@pre && next_left == next_left@pre && stack == stack@pre &&
      1 <= n && n <= 500000 && 1 <= i && i <= n+1 && 0 <= top && top < i &&
      DungeonSums(a,p,rq,lq,n,n+1) && AttackMaximum(a,n+1,maximum_attack) &&
      1 <= maximum_attack && maximum_attack <= 1000000000 &&
      Zlength(a) == n+2 && Zlength(p) == n+2 && Zlength(rq) == n+2 && Zlength(lq) == n+2 &&
      Zlength(nr) == n+2 && Zlength(nl) == n+2 && Zlength(st) == n+2 && Zlength(p0) == n+2 &&
      Zlength(rq0) == n+2 && Zlength(lq0) == n+2 && Zlength(nr0) == n+2 && Zlength(nl0) == n+2 &&
      Zlength(st0) == n+2 &&
      RightGreater(rq,nr,n,1,n) && LeftGreater(lq,nl,n,1,i-1) &&
      LeftSkyline(lq,st,n,i,top,-1000000000000000) &&
      (0 < top => 1 <= Znth(top-1,st,0) && Znth(top-1,st,0) <= n) &&
      IntArray::full(attack, n+2, a) *
      Int64Array::full(prefix, n+2, p) *
      Int64Array::full(right_requirement, n+2, rq) *
      Int64Array::full(left_requirement, n+2, lq) *
      IntArray::full(next_right, n+2, nr) *
      IntArray::full(next_left, n+2, nl) *
      IntArray::full(stack, n+2, st)
    */
    while (i <= n) {
        /*@ Inv Assert exists p rq lq nr nl st,
          n == n@pre && attack == attack@pre && prefix == prefix@pre &&
          right_requirement == right_requirement@pre && left_requirement == left_requirement@pre &&
          next_right == next_right@pre && next_left == next_left@pre && stack == stack@pre &&
          1 <= n && n <= 500000 && 1 <= i && i <= n && 0 <= top && top < i &&
          DungeonSums(a,p,rq,lq,n,n+1) && AttackMaximum(a,n+1,maximum_attack) &&
          1 <= maximum_attack && maximum_attack <= 1000000000 &&
          Zlength(a) == n+2 && Zlength(p) == n+2 && Zlength(rq) == n+2 && Zlength(lq) == n+2 &&
          Zlength(nr) == n+2 && Zlength(nl) == n+2 && Zlength(st) == n+2 && Zlength(p0) == n+2 &&
          Zlength(rq0) == n+2 && Zlength(lq0) == n+2 && Zlength(nr0) == n+2 &&
          Zlength(nl0) == n+2 && Zlength(st0) == n+2 &&
          RightGreater(rq,nr,n,1,n) && LeftGreater(lq,nl,n,1,i-1) &&
          LeftSkyline(lq,st,n,i,top,Znth(i,lq,0)) &&
          (0 < top => 1 <= Znth(top-1,st,0) && Znth(top-1,st,0) <= n) &&
          IntArray::full(attack, n+2, a) *
          Int64Array::full(prefix, n+2, p) *
          Int64Array::full(right_requirement, n+2, rq) *
          Int64Array::full(left_requirement, n+2, lq) *
          IntArray::full(next_right, n+2, nr) *
          IntArray::full(next_left, n+2, nl) *
          IntArray::full(stack, n+2, st)
        */
        while (top && left_requirement[stack[top - 1]] <= left_requirement[i]) {
            top = top - 1;
        }
        next_left[i] = top ? stack[top - 1] : 0;
        stack[top] = i;
        top = top + 1;
        i = i + 1;
    }
    return maximum_attack;
}

int coordinate_rank(int n, int *coordinate, long long position)
/*@ With (x : list Z)
    Require Zlength(x) == n+2 && 1 <= n && n <= 500000 && -1000001000000001 <= position &&
    position <= 1000001000000000 &&
      (forall k, 1 <= k && k <= n => -1000000000 <= Znth(k,x,0) && Znth(k,x,0) <= 1000000000) &&
      mono_inc(sublist(1,n+1,x)) && IntArray::full(coordinate,n+2,x)
    Ensure 0 <= __return && __return <= n &&
      (forall k, 1 <= k && k <= __return => Znth(k,x,0) <= position) &&
      (forall k, __return < k && k <= n => position < Znth(k,x,0)) &&
      Zlength(x) == n+2 && IntArray::full(coordinate,n+2,x)
*/
{
    int low = 0;
    int high = n;
    /*@ Inv Assert n == n@pre && coordinate == coordinate@pre && position == position@pre &&
      1 <= n && n <= 500000 && -1000001000000001 <= position && position <= 1000001000000000 &&
      0 <= low && low <= high && high <= n && Zlength(x) == n+2 &&
      (forall k, 1 <= k && k <= n => -1000000000 <= Znth(k,x,0) && Znth(k,x,0) <= 1000000000) &&
      mono_inc(sublist(1,n+1,x)) &&
      (forall k, 1 <= k && k <= low => Znth(k,x,0) <= position) &&
      (forall k, high < k && k <= n => position < Znth(k,x,0)) &&
      IntArray::full(coordinate,n+2,x)
    */
    while (low < high) {
        int middle = (low + high + 1) / 2;
        /*@ Assert n == n@pre && coordinate == coordinate@pre && position == position@pre &&
          1 <= n && n <= 500000 && -1000001000000001 <= position && position <= 1000001000000000 &&
          0 <= low && low < middle && middle <= high && high <= n &&
          middle == (low+high+1)/2 && Zlength(x) == n+2 &&
          (forall k, 1 <= k && k <= n => -1000000000 <= Znth(k,x,0) && Znth(k,x,0) <= 1000000000) &&
          mono_inc(sublist(1,n+1,x)) &&
          (forall k, 1 <= k && k <= low => Znth(k,x,0) <= position) &&
          (forall k, high < k && k <= n => position < Znth(k,x,0)) &&
          IntArray::full(coordinate,n+2,x)
        */
        if (coordinate[middle] <= position) {
            low = middle;
        } else {
            high = middle - 1;
        }
    }
    return low;
}

int first_right_wall(int n, long long *right_requirement, int *next_right,
                     int start, long long threshold)
/*@ With (rq nr : list Z)
    Require Zlength(rq) == n+2 && Zlength(nr) == n+2 && 1 <= n && n <= 500000 && 1 <= start &&
    start <= n+1 &&
      -1000000000000000 <= threshold && threshold <= 1000000000000000 &&
      RightGreater(rq,nr,n,1,n) &&
      Int64Array::full(right_requirement,n+2,rq) * IntArray::full(next_right,n+2,nr)
    Ensure start <= __return && __return <= n+1 &&
      (__return <= n => threshold < Znth(__return,rq,0)) &&
      (forall k, start <= k && k < __return => Znth(k,rq,0) <= threshold) &&
      RightGreater(rq,nr,n,1,n) && Zlength(rq) == n+2 && Zlength(nr) == n+2 &&
      Int64Array::full(right_requirement,n+2,rq) * IntArray::full(next_right,n+2,nr)
*/
{
    /*@ Inv Assert n == n@pre && right_requirement == right_requirement@pre && next_right == next_right@pre &&
      threshold == threshold@pre && 1 <= n && n <= 500000 &&
      1 <= start@pre && start@pre <= start && start <= n+1 &&
      -1000000000000000 <= threshold && threshold <= 1000000000000000 &&
      RightGreater(rq,nr,n,1,n) && Zlength(rq) == n+2 && Zlength(nr) == n+2 &&
      (forall k, start@pre <= k && k < start => Znth(k,rq,0) <= threshold) &&
      Int64Array::full(right_requirement,n+2,rq) * IntArray::full(next_right,n+2,nr)
    */
    while (start <= n && right_requirement[start] <= threshold) {
        start = next_right[start];
    }
    return start;
}

int first_left_wall(long long *left_requirement, int *next_left,
                    int start, long long threshold)
/*@ With (lq nl : list Z) (n : Z)
    Require Zlength(lq) == n+2 && Zlength(nl) == n+2 && 1 <= n && n <= 500000 && 0 <= start &&
    start <= n &&
      -1000000000000000 <= threshold && threshold <= 1000000000000000 &&
      LeftGreater(lq,nl,n,1,n) &&
      Int64Array::full(left_requirement,n+2,lq) * IntArray::full(next_left,n+2,nl)
    Ensure 0 <= __return && __return <= start &&
      (0 < __return => threshold < Znth(__return,lq,0)) &&
      (forall k, __return < k && k <= start => Znth(k,lq,0) <= threshold) &&
      LeftGreater(lq,nl,n,1,n) && Zlength(lq) == n+2 && Zlength(nl) == n+2 &&
      Int64Array::full(left_requirement,n+2,lq) * IntArray::full(next_left,n+2,nl)
*/
{
    /*@ Inv Assert left_requirement == left_requirement@pre && next_left == next_left@pre && threshold == threshold@pre &&
      1 <= n && n <= 500000 && 0 <= start && start <= start@pre && start@pre <= n &&
      -1000000000000000 <= threshold && threshold <= 1000000000000000 &&
      LeftGreater(lq,nl,n,1,n) && Zlength(lq) == n+2 && Zlength(nl) == n+2 &&
      (forall k, start < k && k <= start@pre => Znth(k,lq,0) <= threshold) &&
      Int64Array::full(left_requirement,n+2,lq) * IntArray::full(next_left,n+2,nl)
    */
    while (start && left_requirement[start] <= threshold) {
        start = next_left[start];
    }
    return start;
}

long long finish_challenge(int n, int *coordinate, long long *prefix,
                          long long *right_requirement, long long *left_requirement,
                          int *next_right, int *next_left, int maximum_attack,
                          long long power, int origin, long long remaining)
/*@ With (a x p rq lq nr nl : list Z)
    Require Zlength(a) == n+2 && Zlength(x) == n+2 && Zlength(p) == n+2 &&
      Zlength(rq) == n+2 && Zlength(lq) == n+2 && Zlength(nr) == n+2 && Zlength(nl) == n+2 &&
      1 <= n && n <= 500000 && 1 <= maximum_attack && maximum_attack <= 1000000000 &&
      1 <= power && power <= 1000000000 && -1000000000 <= origin && origin <= 1000000000 &&
      1 <= remaining && remaining <= 1000000000000000 &&
      (forall k, 1 <= k && k <= n => 1 <= Znth(k,a,0) && Znth(k,a,0) <= 1000000000) &&
      (forall k, 1 <= k && k <= n => -1000000000 <= Znth(k,x,0) && Znth(k,x,0) <= 1000000000) &&
      mono_inc(sublist(1,n+1,x)) &&
      (forall k, 1 <= k && k <= n => origin != Znth(k,x,0)) &&
      DungeonTables(a,p,rq,lq,nr,nl,n,maximum_attack) &&
      IntArray::full(coordinate,n+2,x) * Int64Array::full(prefix,n+2,p) *
      Int64Array::full(right_requirement,n+2,rq) * Int64Array::full(left_requirement,n+2,lq) *
      IntArray::full(next_right,n+2,nr) * IntArray::full(next_left,n+2,nl)
    Ensure BraveResult(n,a,x,power,origin,remaining,__return) &&
      1 <= __return && __return <= 500001000000000 &&
      IntArray::full(coordinate,n+2,x) * Int64Array::full(prefix,n+2,p) *
      Int64Array::full(right_requirement,n+2,rq) * Int64Array::full(left_requirement,n+2,lq) *
      IntArray::full(next_right,n+2,nr) * IntArray::full(next_left,n+2,nl)
*/
{
    int right = coordinate_rank(n, coordinate, origin);
    int left = right + 1;
    long long position = origin;
    int direction = 1;
    int bounced = 0;
    /*@ Inv Assert n == n@pre && coordinate == coordinate@pre && prefix == prefix@pre &&
      right_requirement == right_requirement@pre && left_requirement == left_requirement@pre &&
      next_right == next_right@pre && next_left == next_left@pre &&
      maximum_attack == maximum_attack@pre && origin == origin@pre &&
      1 <= n && n <= 500000 && 1 <= maximum_attack && maximum_attack <= 1000000000 &&
      1 <= power@pre && power@pre <= 1000000000 && -1000000000 <= origin && origin <= 1000000000 &&
      1 <= remaining@pre && remaining@pre <= 1000000000000000 &&
      0 <= remaining && remaining <= remaining@pre &&
      1 <= left && left <= n+1 && 0 <= right && right <= n && left <= right+1 &&
      1 <= power && power <= 500001000000000 &&
      power == power@pre + sum(sublist(left,right+1,a)) &&
      -1000000000 <= position && position <= 1000000000 &&
      (direction == 1 || direction == -1) && (bounced == 0 || bounced == 1) &&
      (bounced == 0 => direction == 1 && position == origin && left == right+1) &&
      (bounced == 1 && direction == 1 => 1 < left && position == Znth(left-1,x,0) &&
      power < Znth(left-1,a,0)) &&
      (bounced == 1 && direction == -1 => right < n && position == Znth(right+1,x,0) &&
      power < Znth(right+1,a,0)) &&
      (1 < left => Znth(left-1,x,0) <= position) &&
      (right < n => position <= Znth(right+1,x,0)) &&
      (right < n && direction == 1 => position < Znth(right+1,x,0)) &&
      (1 < left && direction == -1 => Znth(left-1,x,0) < position) &&
      (forall k, 1 <= k && k <= n => -1000000000 <= Znth(k,x,0) && Znth(k,x,0) <= 1000000000) &&
      mono_inc(sublist(1,n+1,x)) &&
      (forall k, 1 <= k && k <= n => origin != Znth(k,x,0)) &&
      DungeonTables(a,p,rq,lq,nr,nl,n,maximum_attack) &&
      Zlength(a) == n+2 && Zlength(x) == n+2 && Zlength(p) == n+2 && Zlength(rq) == n+2 &&
      Zlength(lq) == n+2 && Zlength(nr) == n+2 && Zlength(nl) == n+2 &&
      ClearedInterval(n,a,x,power@pre,origin,remaining@pre,left,right,position,power,direction,remaining) &&
      IntArray::full(coordinate,n+2,x) * Int64Array::full(prefix,n+2,p) *
      Int64Array::full(right_requirement,n+2,rq) * Int64Array::full(left_requirement,n+2,lq) *
      IntArray::full(next_right,n+2,nr) * IntArray::full(next_left,n+2,nl)
    */
    while (remaining > 0) {
        if (direction == 1) {
            if (right == n || coordinate[right + 1] - position > remaining) {
                return power;
            }
        } else {
            if (left == 1 || position - coordinate[left - 1] > remaining) {
                return power;
            }
        }
        if (power >= maximum_attack) {
            if (direction == 1) {
                int block_end = coordinate_rank(n, coordinate, position + remaining);
                if (block_end < right) {
                    block_end = right;
                }
                return power + prefix[block_end] - prefix[right];
            } else {
                int block_end = coordinate_rank(n, coordinate, position - remaining - 1) + 1;
                if (block_end > left) {
                    block_end = left;
                }
                return power + prefix[left - 1] - prefix[block_end - 1];
            }
        }
        if (direction == 1) {
            int wall = first_right_wall(n, right_requirement, next_right,
                                        right + 1, power - prefix[right]);
            if (wall > n || coordinate[wall] - position > remaining) {
                int block_end = coordinate_rank(n, coordinate, position + remaining);
                if (block_end < right) {
                    block_end = right;
                }
                return power + prefix[block_end] - prefix[right];
            }
            int eaten = wall - right - 1;
            power = power + prefix[wall - 1] - prefix[right];
            right = wall - 1;
            remaining = remaining - (coordinate[wall] - position);
            position = coordinate[wall];
            if (bounced && eaten == 0) {
                return power;
            }
        } else {
            int wall = first_left_wall(left_requirement, next_left,
                                       left - 1, power + prefix[left - 1]);
            if (wall == 0 || position - coordinate[wall] > remaining) {
                int block_end = coordinate_rank(n, coordinate, position - remaining - 1) + 1;
                if (block_end > left) {
                    block_end = left;
                }
                return power + prefix[left - 1] - prefix[block_end - 1];
            }
            int eaten = left - wall - 1;
            power = power + prefix[left - 1] - prefix[wall];
            left = wall + 1;
            remaining = remaining - (position - coordinate[wall]);
            position = coordinate[wall];
            if (bounced && eaten == 0) {
                return power;
            }
        }
        direction = -direction;
        bounced = 1;
    }
    return power;
}
