/*@ Extern
 (nil : {A} -> list A) (cons : {A} -> A -> list A -> list A)
 (app : {A} -> list A -> list A -> list A)
 (Zlength : {A} -> list A -> Z) (Znth : {A} -> Z -> list A -> A -> A)
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (replace_Znth : {A} -> Z -> A -> list A -> list A)
 (should_be_equal : {A} -> A -> A -> Prop)
 (dup_data_at_error : Z -> Assertion) (dup_data_at_error_prop : Prop)
 (CharArray::full : Z -> Z -> list Z -> Assertion)
 (CharArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (CharArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (CharArray::undef_full : Z -> Z -> Assertion)
 (CharArray::undef_seg : Z -> Z -> Z -> Assertion)
 (CharArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
 (IntArray::full : Z -> Z -> list Z -> Assertion)
 (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::undef_full : Z -> Z -> Assertion)
 (IntArray::undef_seg : Z -> Z -> Z -> Assertion)
 (IntArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
 (edit_binary_pair : list Z -> list Z -> Z -> Prop)
 (edit_spec : list Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (edit_block : list Z -> Z -> Z -> Prop)
 (edit_count : list Z -> Z -> Z)
 (edit_boundary : list Z -> Z -> Prop)
 (edit_stock : list Z -> Z -> Z -> list Z -> Prop)
 (edit_frontier : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> list Z -> list Z -> Z -> Prop)
*/
/*@ include strategies "../../../../verification/builtin/common.strategies" */
/*@ include strategies "../../../../verification/builtin/char_array.strategies" */
/*@ include strategies "../../../../verification/builtin/int_array.strategies" */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2024.P11361.edit_lib */

void read_block(const char s[], const char movable[], int n, int start,
                int *block_end, int remaining[])
/*@ With (s0 : list Z) (t0 : list Z) (oldc : list Z) (olde : Z)
 Require
   1 <= n && n <= 100000 && 0 <= start && start < n &&
   Zlength(s0) == n && Zlength(t0) == n && Zlength(oldc) == 2 &&
   edit_binary_pair(s0,t0,n) &&
   edit_boundary(t0,start) &&
   CharArray::full(s,n,s0) * CharArray::full(movable,n,t0) *
   IntArray::full(remaining,2,oldc) * data_at(block_end,int,olde)
 Ensure exists e c,
   start < e && e <= n && Zlength(s0) == n && Zlength(t0) == n &&
   Zlength(c) == 2 && edit_block(t0,start,e) &&
   Znth(0,c,0) == edit_count(sublist(start,e,s0),48) &&
   Znth(1,c,0) == edit_count(sublist(start,e,s0),49) &&
   0 <= Znth(0,c,0) && 0 <= Znth(1,c,0) &&
   Znth(0,c,0) + Znth(1,c,0) == e - start &&
   edit_boundary(t0,e) &&
   CharArray::full(s,n,s0) * CharArray::full(movable,n,t0) *
   IntArray::full(remaining,2,c) * data_at(block_end,int,e)
*/
{
    int last = start + 1;
    if (movable[start] == '1') {
        /*@ Inv Assert
          s == s@pre && movable == movable@pre && n == n@pre &&
          start == start@pre && remaining == remaining@pre &&
          block_end == block_end@pre &&
          1 <= n && n <= 100000 && 0 <= start && start < last && last <= n &&
          Zlength(s0) == n && Zlength(t0) == n && Zlength(oldc) == 2 &&
          edit_binary_pair(s0,t0,n) &&
          edit_boundary(t0,start) &&
          (forall (j : Z), (start <= j && j < last) => Znth(j,t0,0) == 49) &&
          CharArray::full(s,n,s0) * CharArray::full(movable,n,t0) *
          IntArray::full(remaining,2,oldc) * data_at(block_end,int,olde)
        */
        while (last < n && movable[last] == '1') {
            last = last + 1;
        }
    }
    remaining[0] = 0;
    remaining[1] = 0;
    /*@ Inv Assert
      exists c,
      s == s@pre && movable == movable@pre && n == n@pre &&
      start == start@pre && remaining == remaining@pre &&
      block_end == block_end@pre &&
      1 <= n && n <= 100000 && 0 <= start && start < last && last <= n &&
      start <= i && i <= last && Zlength(s0) == n && Zlength(t0) == n && Zlength(c) == 2 &&
      edit_binary_pair(s0,t0,n) &&
      edit_block(t0,start,last) &&
      edit_boundary(t0,last) &&
      Znth(0,c,0) == edit_count(sublist(start,i,s0),48) &&
      Znth(1,c,0) == edit_count(sublist(start,i,s0),49) &&
      0 <= Znth(0,c,0) && 0 <= Znth(1,c,0) &&
      Znth(0,c,0) + Znth(1,c,0) == i - start &&
      CharArray::full(s,n,s0) * CharArray::full(movable,n,t0) *
      IntArray::full(remaining,2,c) * data_at(block_end,int,olde)
    */
    for (int i = start; i < last; i = i + 1) {
        /*@ Assert exists c,
          s == s@pre && movable == movable@pre && n == n@pre &&
          start == start@pre && remaining == remaining@pre &&
          block_end == block_end@pre &&
          1 <= n && n <= 100000 && 0 <= start && start < last && last <= n &&
          start <= i && i < last && Zlength(s0) == n && Zlength(t0) == n && Zlength(c) == 2 &&
          48 <= Znth(i,s0,0) && Znth(i,s0,0) <= 49 &&
          edit_binary_pair(s0,t0,n) &&
          edit_block(t0,start,last) && edit_boundary(t0,last) &&
          Znth(0,c,0) == edit_count(sublist(start,i,s0),48) &&
          Znth(1,c,0) == edit_count(sublist(start,i,s0),49) &&
          0 <= Znth(0,c,0) && 0 <= Znth(1,c,0) &&
          Znth(0,c,0) + Znth(1,c,0) == i - start &&
          CharArray::full(s,n,s0) * CharArray::full(movable,n,t0) *
          IntArray::full(remaining,2,c) * data_at(block_end,int,olde)
        */
        remaining[s[i] - '0'] = remaining[s[i] - '0'] + 1;
    }
    *block_end = last;
}

int maximum_matches(int n, const char s1[], const char s2[],
                    const char t1[], const char t2[])
/*@ With (u : list Z) (v : list Z) (p : list Z) (q : list Z)
 Require
   1 <= n && n <= 100000 &&
   Zlength(u) == n && Zlength(v) == n && Zlength(p) == n && Zlength(q) == n &&
   edit_binary_pair(u,p,n) && edit_binary_pair(v,q,n) &&
   CharArray::full(s1,n,u) * CharArray::full(s2,n,v) *
   CharArray::full(t1,n,p) * CharArray::full(t2,n,q)
 Ensure
   edit_spec(u,v,p,q,__return) &&
   CharArray::full(s1,n,u) * CharArray::full(s2,n,v) *
   CharArray::full(t1,n,p) * CharArray::full(t2,n,q)
*/
{
    int end1 = 0;
    int end2 = 0;
    int count1[2];
    int count2[2];
    int answer = 0;
    count1[0] = 0;
    count1[1] = 0;
    count2[0] = 0;
    count2[1] = 0;
    /*@ Inv Assert
      exists c1 c2,
      n == n@pre && s1 == s1@pre && s2 == s2@pre &&
      t1 == t1@pre && t2 == t2@pre &&
      1 <= n && n <= 100000 && 0 <= i && i <= n &&
      i <= end1 && end1 <= n && i <= end2 && end2 <= n &&
      0 <= answer && answer <= i &&
      Zlength(u) == n && Zlength(v) == n && Zlength(p) == n && Zlength(q) == n &&
      Zlength(c1) == 2 && Zlength(c2) == 2 &&
      edit_binary_pair(u,p,n) && edit_binary_pair(v,q,n) &&
      edit_stock(p,i,end1,c1) && edit_stock(q,i,end2,c2) &&
      edit_boundary(p,end1) && edit_boundary(q,end2) &&
      edit_frontier(u,v,p,q,i,end1,end2,c1,c2,answer) &&
      CharArray::full(s1,n,u) * CharArray::full(s2,n,v) *
      CharArray::full(t1,n,p) * CharArray::full(t2,n,q) *
      IntArray::full(count1,2,c1) * IntArray::full(count2,2,c2)
    */
    for (int i = 0; i < n; i = i + 1) {
        if (i == end1) {
            read_block(s1, t1, n, i, &end1, (int *)&count1);
        }
        if (i == end2) {
            read_block(s2, t2, n, i, &end2, (int *)&count2);
        }
        /*@ Assert exists c1 c2,
          n == n@pre && s1 == s1@pre && s2 == s2@pre &&
          t1 == t1@pre && t2 == t2@pre &&
          1 <= n && n <= 100000 && 0 <= i && i < n &&
          i < end1 && end1 <= n && i < end2 && end2 <= n &&
          0 <= answer && answer <= i &&
          Zlength(u) == n && Zlength(v) == n && Zlength(p) == n && Zlength(q) == n &&
          Zlength(c1) == 2 && Zlength(c2) == 2 &&
          edit_binary_pair(u,p,n) && edit_binary_pair(v,q,n) &&
          edit_stock(p,i,end1,c1) && edit_stock(q,i,end2,c2) &&
          edit_boundary(p,end1) && edit_boundary(q,end2) &&
          0 <= Znth(0,c1,0) && 0 <= Znth(1,c1,0) &&
          0 <= Znth(0,c2,0) && 0 <= Znth(1,c2,0) &&
          Znth(0,c1,0) + Znth(1,c1,0) == end1 - i &&
          Znth(0,c2,0) + Znth(1,c2,0) == end2 - i &&
          edit_frontier(u,v,p,q,i,end1,end2,c1,c2,answer) &&
          CharArray::full(s1,n,u) * CharArray::full(s2,n,v) *
          CharArray::full(t1,n,p) * CharArray::full(t2,n,q) *
          IntArray::full(count1,2,c1) * IntArray::full(count2,2,c2)
        */
        int a;
        int b;
        if (count1[0] && count2[0]) {
            a = 0;
            b = 0;
        } else if (count1[1] && count2[1]) {
            a = 1;
            b = 1;
        } else {
            a = count1[0] == 0;
            b = count2[0] == 0;
        }
        count1[a] = count1[a] - 1;
        count2[b] = count2[b] - 1;
        answer = answer + (a == b);
    }
    return answer;
}
