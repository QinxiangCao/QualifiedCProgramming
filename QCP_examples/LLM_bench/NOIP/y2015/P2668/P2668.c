#include "int_array_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2668.p2668_lib */
/*@ Extern (need : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z)
(checked_move_prefix : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(hand : list Z -> Prop) (prefix_count : list Z -> Z -> Z) (minimum : list Z -> Z -> Prop)
(candidate : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(try_params : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(feasible_candidate : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(nonempty_candidate : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(pivot_touch : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(prefix_applied : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(try_check_state : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(try_subtract_state : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(try_restore_state : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(subtract_need : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
(restore_need : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
(minimum_run_length : Z -> Z)
(best_after_quad_prefix : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(best_after_triple_prefix : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(best_after_run_prefix : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
(best_after_rank_groups : list Z -> Z -> Z -> Z -> Prop) */
int cards_solve(int *c)
/*@ solve_call <= solve_body
 With h Require hand(h) && IntArray::full(c,15,h)
 Ensure IntArray::full(c,15,h) && minimum(h,__return) */;
int cards_try(int *c,int lo,int hi,int q,int a,int b,int w)
/*@ try_call <= try_body
 With h Require hand(h) && 0<=lo && lo<=hi && hi<15 &&
 1<=q && q<=4 && -1<=a && a<15 && -1<=b && b<15 && 0<=w && w<=2 &&
 IntArray::full(c,15,h)
 Ensure IntArray::full(c,15,h) && 1<=__return && __return<=24 &&
 candidate(h,lo,hi,q,a,b,w,__return) */;

int cards_solve(int *c)
/*@ solve_body
    With h
    Require hand(h) && IntArray::full(c,15,h)
    Ensure IntArray::full(c,15,h) && minimum(h,__return)
*/
{
    int best = 0;
    {
        int scanned = 0;
        /*@ Inv Assert
            c == c@pre && hand(h) &&
            IntArray::full(c,15,h) &&
            0 <= scanned && scanned <= 15 && best == prefix_count(h,scanned)
        */
        while (scanned < 15) {
            best = best + c[scanned];
            scanned = scanned + 1;
        }
    }
    if (best == 0) {
        return 0;
    }
    int pivot = 0;
    /*@ Inv Assert
        c == c@pre && hand(h) &&
        IntArray::full(c,15,h) &&
        best == prefix_count(h,15) && best != 0 &&
        0 <= pivot && pivot <= 14 && prefix_count(h,pivot) == 0
    */
    while (pivot < 14 && c[pivot] == 0) {
        pivot = pivot + 1;
    }
    {
        int count = 1;
        /*@ Inv Assert
            c == c@pre && hand(h) &&
            IntArray::full(c,15,h) &&
            best_after_rank_groups(h,pivot,best,count) &&
            0 <= pivot && pivot <= 14 && 1 <= count && count <= 5
        */
        while (count <= 4) {
            if (pivot < 13 || count == 1) {
                int result = cards_try(c,pivot,pivot,count,-1,-1,0);
                if (result < best) {
                    best = result;
                }
            }
            count = count + 1;
        }
    }
    if (pivot == 13) {
        int result = cards_try(c,13,14,1,-1,-1,0);
        if (result < best) {
            best = result;
        }
    }
    {
        int count = 1;
        /*@ Inv Assert
            c == c@pre && hand(h) &&
            IntArray::full(c,15,h) &&
            best_after_run_prefix(h,pivot,best,count,0,0) &&
            0 <= pivot && pivot <= 14 && 1 <= count && count <= 4
        */
        while (count <= 3) {
            int minimum_length = 5;
            if (count == 2) {
                minimum_length = 3;
            }
            if (count == 3) {
                minimum_length = 2;
            }
            int first_rank = 0;
            /*@ Inv Assert
                c == c@pre && hand(h) &&
                IntArray::full(c,15,h) &&
                best_after_run_prefix(h,pivot,best,count,first_rank,0) &&
                minimum_length == minimum_run_length(count) &&
                0 <= pivot && pivot <= 14 && 1 <= count && count <= 3 &&
                2 <= minimum_length && minimum_length <= 5 &&
                0 <= first_rank && first_rank <= 12
            */
            while (first_rank < 12) {
                int last_rank = first_rank + minimum_length - 1;
                /*@ Inv Assert
                    c == c@pre && hand(h) &&
                    IntArray::full(c,15,h) &&
                    best_after_run_prefix(h,pivot,best,count,first_rank,last_rank) &&
                    minimum_length == minimum_run_length(count) &&
                    0 <= pivot && pivot <= 14 && 1 <= count && count <= 3 &&
                    2 <= minimum_length && minimum_length <= 5 &&
                    0 <= first_rank && first_rank < 12 &&
                    first_rank + minimum_length - 1 <= last_rank && last_rank <= 15
                */
                while (last_rank < 12) {
                    if (first_rank <= pivot && pivot <= last_rank) {
                        int result = cards_try(c,first_rank,last_rank,count,-1,-1,0);
                        if (result < best) {
                            best = result;
                        }
                    }
                    last_rank = last_rank + 1;
                }
                first_rank = first_rank + 1;
            }
            count = count + 1;
        }
    }
    int body_rank = 0;
    /*@ Inv Assert
        c == c@pre && hand(h) &&
        IntArray::full(c,15,h) &&
        best_after_triple_prefix(h,pivot,best,body_rank,0,1) &&
        0 <= pivot && pivot <= 14 && 0 <= body_rank && body_rank <= 13
    */
    while (body_rank < 13) {
        {
            int attachment = 0;
            /*@ Inv Assert
                c == c@pre && hand(h) &&
                IntArray::full(c,15,h) &&
                best_after_triple_prefix(h,pivot,best,body_rank,attachment,1) &&
                0 <= pivot && pivot <= 14 && 0 <= body_rank && body_rank < 13 &&
                0 <= attachment && attachment <= 15
            */
            while (attachment < 15) {
                int width = 1;
                /*@ Inv Assert
                    c == c@pre && hand(h) &&
                    IntArray::full(c,15,h) &&
                    best_after_triple_prefix(h,pivot,best,body_rank,attachment,width) &&
                    0 <= pivot && pivot <= 14 && 0 <= body_rank && body_rank < 13 &&
                    0 <= attachment && attachment < 15 && 1 <= width && width <= 3
                */
                while (width <= 2) {
                    if (attachment != body_rank && (width == 1 || attachment < 13) &&
                        (pivot == body_rank || pivot == attachment)) {
                        int result = cards_try(c,body_rank,body_rank,3,attachment,-1,width);
                        if (result < best) {
                            best = result;
                        }
                    }
                    width = width + 1;
                }
                attachment = attachment + 1;
            }
        }
        {
            int first_attachment = 0;
            /*@ Inv Assert
                c == c@pre && hand(h) &&
                IntArray::full(c,15,h) &&
                best_after_quad_prefix(h,pivot,best,body_rank,first_attachment,0,1) &&
                0 <= pivot && pivot <= 14 && 0 <= body_rank && body_rank < 13 &&
                0 <= first_attachment && first_attachment <= 15
            */
            while (first_attachment < 15) {
                int second_attachment = first_attachment;
                /*@ Inv Assert
                    c == c@pre && hand(h) &&
                    IntArray::full(c,15,h) &&
                    best_after_quad_prefix(h,pivot,best,body_rank,first_attachment,second_attachment,1) &&
                    0 <= pivot && pivot <= 14 && 0 <= body_rank && body_rank < 13 &&
                    0 <= first_attachment && first_attachment < 15 &&
                    first_attachment <= second_attachment && second_attachment <= 15
                */
                while (second_attachment < 15) {
                    int width = 1;
                    /*@ Inv Assert
                        c == c@pre && hand(h) &&
                        IntArray::full(c,15,h) &&
                        best_after_quad_prefix(h,pivot,best,body_rank,first_attachment,second_attachment,
                            width) &&
                        0 <= pivot && pivot <= 14 && 0 <= body_rank && body_rank < 13 &&
                        0 <= first_attachment && first_attachment < 15 &&
                        first_attachment <= second_attachment && second_attachment < 15 &&
                        1 <= width && width <= 3
                    */
                    while (width <= 2) {
                        if (first_attachment != body_rank && second_attachment != body_rank &&
                            (width == 1 || second_attachment < 13) &&
                            (pivot == body_rank || pivot == first_attachment || pivot == second_attachment)) {
                            int result = cards_try(c,body_rank,body_rank,4,first_attachment,second_attachment,width);
                            if (result < best) {
                                best = result;
                            }
                        }
                        width = width + 1;
                    }
                    second_attachment = second_attachment + 1;
                }
                first_attachment = first_attachment + 1;
            }
        }
        body_rank = body_rank + 1;
    }
    return best;
}



int cards_needed(int rank, int first, int last, int count, int extra_first,
                 int extra_second, int width)
/*@
    Require 0 <= count && count <= 4 && 0 <= width && width <= 2
    Ensure __return == need(rank,first,last,count,extra_first,extra_second,width) &&
           0 <= __return && __return <= 8
*/
{
    int amount = 0;
    if (first <= rank && rank <= last) {
        amount = count;
    }
    if (rank == extra_first) {
        amount = amount + width;
    }
    if (rank == extra_second) {
        amount = amount + width;
    }
    return amount;
}

int cards_try(int *c, int lo, int hi, int q, int a, int b, int w)
/*@ try_body
    With h
    Require hand(h) && 0 <= lo && lo <= hi && hi < 15 &&
            1 <= q && q <= 4 && -1 <= a && a < 15 && -1 <= b && b < 15 &&
            0 <= w && w <= 2 && IntArray::full(c,15,h)
    Ensure IntArray::full(c,15,h) && 1 <= __return && __return <= 24 &&
           candidate(h,lo,hi,q,a,b,w,__return)
*/
{
    {
        int rank = 0;
        /*@ Inv Assert
            c == c@pre && lo == lo@pre && hi == hi@pre && q == q@pre &&
            a == a@pre && b == b@pre && w == w@pre && hand(h) &&
            IntArray::full(c,15,h) &&
            0 <= rank && rank <= 15 && 1 <= q && q <= 4 && 0 <= w && w <= 2 &&
            checked_move_prefix(h,rank,lo,hi,q,a,b,w)
        */
        while (rank < 15) {
            int amount = cards_needed(rank,lo,hi,q,a,b,w);
            if (c[rank] < amount) {
                return 24;
            }
            rank = rank + 1;
        }
    }
    {
        int rank = 0;
        /*@ Inv Assert exists current,
            c == c@pre && lo == lo@pre && hi == hi@pre && q == q@pre &&
            a == a@pre && b == b@pre && w == w@pre && hand(h) && hand(current) &&
            IntArray::full(c,15,current) &&
            0 <= rank && rank <= 15 && 1 <= q && q <= 4 && 0 <= w && w <= 2 &&
            feasible_candidate(h,lo,hi,q,a,b,w) &&
            try_subtract_state(h,current,rank,lo,hi,q,a,b,w)
        */
        while (rank < 15) {
            int amount = cards_needed(rank,lo,hi,q,a,b,w);
            c[rank] = c[rank] - amount;
            rank = rank + 1;
        }
    }
    /*@ Assert exists current,
        c == c@pre && lo == lo@pre && hi == hi@pre && q == q@pre &&
            a == a@pre && b == b@pre && w == w@pre && hand(h) && hand(current) && IntArray::full(c,15,current) &&
        current == subtract_need(h,lo,hi,q,a,b,w) &&
        1 <= q && q <= 4 && 0 <= w && w <= 2 &&
        feasible_candidate(h,lo,hi,q,a,b,w)
    */
    int rest_best = cards_solve(c);
    {
        int rank = 0;
        /*@ Inv Assert exists current,
            c == c@pre && lo == lo@pre && hi == hi@pre && q == q@pre &&
            a == a@pre && b == b@pre && w == w@pre && hand(h) &&
            IntArray::full(c,15,current) &&
            0 <= rank && rank <= 15 && 1 <= q && q <= 4 && 0 <= w && w <= 2 &&
            hand(subtract_need(h,lo,hi,q,a,b,w)) &&
            minimum(subtract_need(h,lo,hi,q,a,b,w),rest_best) &&
            feasible_candidate(h,lo,hi,q,a,b,w) &&
            try_restore_state(h,current,subtract_need(h,lo,hi,q,a,b,w),rank,lo,hi,q,a,b,w)
        */
        while (rank < 15) {
            int amount = cards_needed(rank,lo,hi,q,a,b,w);
            c[rank] = c[rank] + amount;
            rank = rank + 1;
        }
    }
    return rest_best + 1;
}
