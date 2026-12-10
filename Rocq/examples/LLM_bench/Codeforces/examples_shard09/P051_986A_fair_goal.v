From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i64], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (_ : Inhabited (@list Z)),
ALL (tree_edges: (@list (Z * Z))),
ALL (goods: (@list Z)),
ALL (edge_u: (@list Z)),
ALL (edge_v: (@list Z)),
ALL (dist_before: (@list (@list Z))),
HoareFun ([i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i64], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as s), ((_ as a), ((_ as eu), ((_ as ev), (_ as cost)))))))) =>
  (“ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (tree_edges)))) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_before inhabitant))) = 100005)) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_seg ( &( "head_" ) ) 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )))
  (fun '((_ as n), ((_ as m), ((_ as k), ((_ as s), ((_ as a), ((_ as eu), ((_ as ev), (_ as cost)))))))) (_ : unit) =>
  (EX (out: (@list Z))  (head_after: (@list Z))  (nxt_after: (@list Z))  (to_after: (@list Z))  (tmp_after: (@list Z))  (dist_after: (@list (@list Z))) ,
  “ (Spec k s tree_edges goods out ) ”
  &&  “ (((@Zlength Z) (out)) = n) ”
  &&  “ (((@Zlength (@list Z)) (dist_after)) = 105) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_after inhabitant))) = 100005)) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 (n + 1 ) out )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) head_after )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nxt_after )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) to_after )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k tmp_after )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_after )))
  F.
End solver.
Module bfs_type.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (m: Z),
ALL (edges: (@list (Z * Z))),
ALL (goods: (@list Z)),
ALL (hd: (@list Z)),
ALL (nx: (@list Z)),
ALL (tlst: (@list Z)),
ALL (dist_before: (@list Z)),
HoareFun ([i32;  * i32; i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as a), ((_ as c), (_ as dist)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (((@Zlength Z) (dist_before)) = 100005) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dist_before )))
  (fun '((_ as n), ((_ as a), ((_ as c), (_ as dist)))) (_ : unit) =>
  (EX (dist_after: (@list Z)) ,
  “ (((@Zlength Z) (dist_after)) = 100005) ”
  &&  “ (BfsRowResult n edges goods c dist_after ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dist_after )))
  F.
End bfs_type.
Module quicksort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module bfs_type.
Definition default : Assertion :=
  func_ptr_spec ( &( "bfs_type" ) ) Specs.bfs_type.default.
End bfs_type.
Module quicksort.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End quicksort.
End FnPtrSpec.

(*----- Function bfs_type -----*)

Definition bfs_type_safety_wit_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (dist_before: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (((@Zlength Z) (dist_before)) = 100005)),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (IntArray.full dist 100005 ((@replace_Znth Z) (v) ((-1)) (dl)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition bfs_type_safety_wit_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (IntArray.full dist 100005 ((@replace_Znth Z) (v) ((-1)) (dl)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_4 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition bfs_type_safety_wit_5 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_6 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  ((( &( "qt" ) )) # Int  |->_)
  **  ((( &( "qh" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_type_safety_wit_7 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  ((( &( "qh" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_type_safety_wit_8 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "qt" ) )) # Int  |-> 0)
  **  ((( &( "qh" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_9 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_type_safety_wit_10 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) (v) (0) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
|--
  “ ((qt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (qt + 1 )) ”
.

Definition bfs_type_safety_wit_11 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) (v) (0) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_12 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) (v) (0) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> (qt + 1 ))
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition bfs_type_safety_wit_13 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) (v) (0) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> (qt + 1 ))
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_14 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) <> c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition bfs_type_safety_wit_15 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) <> c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_16 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  ((( &( "u" ) )) # Int  |-> (Znth (qh - 0 ) Q 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ ((qh + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (qh + 1 )) ”
.

Definition bfs_type_safety_wit_17 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  ((( &( "u" ) )) # Int  |-> (Znth (qh - 0 ) Q 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_18 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : ((-1) <= e)) (PreH22 : (e < (2 * m ))) (PreH23 : (((@Zlength Z) (dl)) = 100005)) (PreH24 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH25 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH26 : (BfsCore n edges goods c Q dl )) (PreH27 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH28 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH29 : (BfsScan m edges nx tlst Q dl u e )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition bfs_type_safety_wit_19 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : ((-1) <= e)) (PreH22 : (e < (2 * m ))) (PreH23 : (((@Zlength Z) (dl)) = 100005)) (PreH24 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH25 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH26 : (BfsCore n edges goods c Q dl )) (PreH27 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH28 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH29 : (BfsScan m edges nx tlst Q dl u e )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_20 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH21 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : (((@Zlength Z) (dl)) = 100005)) (PreH25 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH26 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl )) (PreH28 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH29 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH30 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  ((( &( "v" ) )) # Int  |-> (Znth e tlst 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_type_safety_wit_21 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  ((( &( "v" ) )) # Int  |-> (Znth e tlst 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ (((Znth u dl 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth u dl 0) + 1 )) ”
.

Definition bfs_type_safety_wit_22 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  ((( &( "v" ) )) # Int  |-> (Znth e tlst 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_safety_wit_23 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  ((( &( "v" ) )) # Int  |-> (Znth e tlst 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
|--
  “ ((qt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (qt + 1 )) ”
.

Definition bfs_type_safety_wit_24 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  ((( &( "v" ) )) # Int  |-> (Znth e tlst 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "qh" ) )) # Int  |-> qh)
  **  ((( &( "qt" ) )) # Int  |-> qt)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_type_entail_wit_1 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (dist_before: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (((@Zlength Z) (dist_before)) = 100005)),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dist_before )
|--
  EX (dl: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ forall (w : Z), (((1 <= w) /\ (w < 1)) -> (((@Znth Z) (w) (dl) (0)) = (-1))) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (dist_before: (@list Z)) (n: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (((@Zlength Z) (dist_before)) = 100005)),
  TT && emp 
|--
  “ forall (w : Z), (((1 <= w) /\ (w < 1)) -> (((@Znth Z) (w) (dist_before) (0)) = (-1))) ”
  &&  emp
).

Definition bfs_type_entail_wit_1_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (dist_before: (@list Z)) (n: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (((@Zlength Z) (dist_before)) = 100005)),
  forall (w : Z), (((1 <= w) /\ (w < 1)) -> (((@Znth Z) (w) (dist_before) (0)) = (-1)))
.

Definition bfs_type_entail_wit_2 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (IntArray.full dist 100005 ((@replace_Znth Z) (v) ((-1)) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
|--
  EX (dl_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ forall (w : Z), (((1 <= w) /\ (w < (v + 1 ))) -> (((@Znth Z) (w) (dl_2) (0)) = (-1))) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  TT && emp 
|--
  “ forall (w : Z), (((1 <= w) /\ (w < (v + 1 ))) -> (((@Znth Z) (w) (((@replace_Znth Z) (v) ((-1)) (dl))) (0)) = (-1))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) ((-1)) (dl)))) = 100005) ”
  &&  emp
).

Definition bfs_type_entail_wit_2_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  forall (w : Z), (((1 <= w) /\ (w < (v + 1 ))) -> (((@Znth Z) (w) (((@replace_Znth Z) (v) ((-1)) (dl))) (0)) = (-1)))
.

Definition bfs_type_entail_wit_2_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (((@Zlength Z) (((@replace_Znth Z) (v) ((-1)) (dl)))) = 100005)
.

Definition bfs_type_entail_wit_3 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
|--
  EX (dl_2: (@list Z))  (Q: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = ((@Zlength Z) (Q))) ”
  &&  “ (0 <= (1 - 1 )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (BfsInit n goods c Q dl_2 1 ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 0 Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) 0 n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  TT && emp 
|--
  “ (BfsInit n goods c (@nil Z) dl 1 ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  emp
).

Definition bfs_type_entail_wit_3_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (BfsInit n goods c (@nil Z) dl 1 )
.

Definition bfs_type_entail_wit_3_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition bfs_type_entail_wit_4_1 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) (v) (0) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (qh = 0) ”
  &&  “ (0 <= (qt + 1 )) ”
  &&  “ ((qt + 1 ) = ((@Zlength Z) (Q_2))) ”
  &&  “ ((qt + 1 ) <= ((v + 1 ) - 1 )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (BfsInit n goods c Q_2 dl_2 (v + 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  TT && emp 
|--
  “ (BfsInit n goods c ((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))) ((@replace_Znth Z) (v) (0) (dl)) (v + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) (0) (dl)))) = 100005) ”
  &&  “ ((qt + 1 ) = ((@Zlength Z) (((@app Z) (Q) (((@cons Z) (v) ((@nil Z)))))))) ”
  &&  emp
).

Definition bfs_type_entail_wit_4_1_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (BfsInit n goods c ((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))) ((@replace_Znth Z) (v) (0) (dl)) (v + 1 ) )
.

Definition bfs_type_entail_wit_4_1_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (((@Zlength Z) (((@replace_Znth Z) (v) (0) (dl)))) = 100005)
.

Definition bfs_type_entail_wit_4_1_split_goal_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  ((qt + 1 ) = ((@Zlength Z) (((@app Z) (Q) (((@cons Z) (v) ((@nil Z))))))))
.

Definition bfs_type_entail_wit_4_2 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) <> c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (qh = 0) ”
  &&  “ (0 <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q_2))) ”
  &&  “ (qt <= ((v + 1 ) - 1 )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (BfsInit n goods c Q_2 dl_2 (v + 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) <> c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  TT && emp 
|--
  “ (BfsInit n goods c Q dl (v + 1 ) ) ”
  &&  emp
).

Definition bfs_type_entail_wit_4_2_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) <> c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (BfsInit n goods c Q dl (v + 1 ) )
.

Definition bfs_type_entail_wit_5 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (qh = 0)) (PreH16 : (0 <= qt)) (PreH17 : (qt = ((@Zlength Z) (Q)))) (PreH18 : (qt <= (v - 1 ))) (PreH19 : (((@Zlength Z) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (0 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q_2))) ”
  &&  “ (qt <= n) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (BfsCore n edges goods c Q_2 dl_2 ) ”
  &&  “ (BfsExpanded n edges Q_2 dl_2 qh ) ”
  &&  “ ((qh < qt) -> (BfsBounded Q_2 dl_2 (((@Znth Z) (((@Znth Z) (qh) (Q_2) (0))) (dl_2) (0)) + 1 ) )) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (qh = 0)) (PreH16 : (0 <= qt)) (PreH17 : (qt = ((@Zlength Z) (Q)))) (PreH18 : (qt <= (v - 1 ))) (PreH19 : (((@Zlength Z) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v )),
  TT && emp 
|--
  “ ((0 < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (0) (Q) (0))) (dl) (0)) + 1 ) )) ”
  &&  “ (BfsExpanded n edges Q dl 0 ) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  emp
).

Definition bfs_type_entail_wit_5_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (qh = 0)) (PreH16 : (0 <= qt)) (PreH17 : (qt = ((@Zlength Z) (Q)))) (PreH18 : (qt <= (v - 1 ))) (PreH19 : (((@Zlength Z) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v )),
  ((0 < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (0) (Q) (0))) (dl) (0)) + 1 ) ))
.

Definition bfs_type_entail_wit_5_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (qh = 0)) (PreH16 : (0 <= qt)) (PreH17 : (qt = ((@Zlength Z) (Q)))) (PreH18 : (qt <= (v - 1 ))) (PreH19 : (((@Zlength Z) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v )),
  (BfsExpanded n edges Q dl 0 )
.

Definition bfs_type_entail_wit_5_split_goal_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (qh = 0)) (PreH16 : (0 <= qt)) (PreH17 : (qt = ((@Zlength Z) (Q)))) (PreH18 : (qt <= (v - 1 ))) (PreH19 : (((@Zlength Z) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v )),
  (BfsCore n edges goods c Q dl )
.

Definition bfs_type_entail_wit_6 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= (qh + 1 )) ”
  &&  “ ((qh + 1 ) <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q_2))) ”
  &&  “ (qt <= n) ”
  &&  “ ((Znth (qh - 0 ) Q 0) = ((@Znth Z) (((qh + 1 ) - 1 )) (Q_2) (0))) ”
  &&  “ (1 <= (Znth (qh - 0 ) Q 0)) ”
  &&  “ ((Znth (qh - 0 ) Q 0) <= n) ”
  &&  “ (0 <= ((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl_2) (0))) ”
  &&  “ (((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl_2) (0)) <= (n - 1 )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (BfsCore n edges goods c Q_2 dl_2 ) ”
  &&  “ (BfsExpanded n edges Q_2 dl_2 ((qh + 1 ) - 1 ) ) ”
  &&  “ (BfsBounded Q_2 dl_2 (((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl_2) (0)) + 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  TT && emp 
|--
  “ (BfsBounded Q dl (((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsExpanded n edges Q dl ((qh + 1 ) - 1 ) ) ”
  &&  “ (((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl) (0)) <= (n - 1 )) ”
  &&  “ (0 <= ((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl) (0))) ”
  &&  “ ((Znth (qh - 0 ) Q 0) <= n) ”
  &&  “ (1 <= (Znth (qh - 0 ) Q 0)) ”
  &&  “ ((Znth (qh - 0 ) Q 0) = ((@Znth Z) (((qh + 1 ) - 1 )) (Q) (0))) ”
  &&  emp
).

Definition bfs_type_entail_wit_6_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (BfsBounded Q dl (((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl) (0)) + 1 ) )
.

Definition bfs_type_entail_wit_6_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (BfsExpanded n edges Q dl ((qh + 1 ) - 1 ) )
.

Definition bfs_type_entail_wit_6_split_goal_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl) (0)) <= (n - 1 ))
.

Definition bfs_type_entail_wit_6_split_goal_4 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (0 <= ((@Znth Z) ((Znth (qh - 0 ) Q 0)) (dl) (0)))
.

Definition bfs_type_entail_wit_6_split_goal_5 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  ((Znth (qh - 0 ) Q 0) <= n)
.

Definition bfs_type_entail_wit_6_split_goal_6 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (1 <= (Znth (qh - 0 ) Q 0))
.

Definition bfs_type_entail_wit_6_split_goal_7 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  ((Znth (qh - 0 ) Q 0) = ((@Znth Z) (((qh + 1 ) - 1 )) (Q) (0)))
.

Definition bfs_type_entail_wit_7 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q_2))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q_2) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl_2) (0))) ”
  &&  “ (((@Znth Z) (u) (dl_2) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= (Znth (u - 1 ) hd 0)) ”
  &&  “ ((Znth (u - 1 ) hd 0) < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (((Znth (u - 1 ) hd 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0)) <= n))) ”
  &&  “ ((((Znth (u - 1 ) hd 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0))) (dl_2) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q_2 dl_2 ) ”
  &&  “ (BfsExpanded n edges Q_2 dl_2 (qh - 1 ) ) ”
  &&  “ (BfsBounded Q_2 dl_2 (((@Znth Z) (u) (dl_2) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q_2 dl_2 u (Znth (u - 1 ) hd 0) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  TT && emp 
|--
  “ (BfsScan m edges nx tlst Q dl u (Znth (u - 1 ) hd 0) ) ”
  &&  “ ((((Znth (u - 1 ) hd 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (((Znth (u - 1 ) hd 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0)) <= n))) ”
  &&  “ ((Znth (u - 1 ) hd 0) < (2 * m )) ”
  &&  “ ((-1) <= (Znth (u - 1 ) hd 0)) ”
  &&  emp
).

Definition bfs_type_entail_wit_7_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  (BfsScan m edges nx tlst Q dl u (Znth (u - 1 ) hd 0) )
.

Definition bfs_type_entail_wit_7_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  ((((Znth (u - 1 ) hd 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))
.

Definition bfs_type_entail_wit_7_split_goal_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  (((Znth (u - 1 ) hd 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth (u - 1 ) hd 0)) (tlst) (0)) <= n)))
.

Definition bfs_type_entail_wit_7_split_goal_4 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  ((Znth (u - 1 ) hd 0) < (2 * m ))
.

Definition bfs_type_entail_wit_7_split_goal_5 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  ((-1) <= (Znth (u - 1 ) hd 0))
.

Definition bfs_type_entail_wit_8_1 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= (qt + 1 )) ”
  &&  “ ((qt + 1 ) = ((@Zlength Z) (Q_2))) ”
  &&  “ ((qt + 1 ) <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q_2) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl_2) (0))) ”
  &&  “ (((@Znth Z) (u) (dl_2) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= (Znth e nx 0)) ”
  &&  “ ((Znth e nx 0) < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (((Znth e nx 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth e nx 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth e nx 0)) (tlst) (0)) <= n))) ”
  &&  “ ((((Znth e nx 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth e nx 0)) (tlst) (0))) (dl_2) (0)) < 0)) -> ((qt + 1 ) < n)) ”
  &&  “ (BfsCore n edges goods c Q_2 dl_2 ) ”
  &&  “ (BfsExpanded n edges Q_2 dl_2 (qh - 1 ) ) ”
  &&  “ (BfsBounded Q_2 dl_2 (((@Znth Z) (u) (dl_2) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q_2 dl_2 u (Znth e nx 0) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  TT && emp 
|--
  “ (BfsScan m edges nx tlst ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) u (Znth e nx 0) ) ”
  &&  “ (BfsBounded ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) (((@Znth Z) (u) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0)) + 1 ) ) ”
  &&  “ (BfsExpanded n edges ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) (qh - 1 ) ) ”
  &&  “ (BfsCore n edges goods c ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) ) ”
  &&  “ ((((Znth e nx 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth e nx 0)) (tlst) (0))) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0)) < 0)) -> ((qt + 1 ) < n)) ”
  &&  “ (((Znth e nx 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth e nx 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth e nx 0)) (tlst) (0)) <= n))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)))) = 100005) ”
  &&  “ ((Znth e nx 0) < (2 * m )) ”
  &&  “ ((-1) <= (Znth e nx 0)) ”
  &&  “ (((@Znth Z) (u) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0)) <= (n - 1 )) ”
  &&  “ (0 <= ((@Znth Z) (u) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0))) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z)))))) (0))) ”
  &&  “ ((qt + 1 ) = ((@Zlength Z) (((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition bfs_type_entail_wit_8_1_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (BfsScan m edges nx tlst ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) u (Znth e nx 0) )
.

Definition bfs_type_entail_wit_8_1_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (BfsBounded ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) (((@Znth Z) (u) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0)) + 1 ) )
.

Definition bfs_type_entail_wit_8_1_split_goal_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (BfsExpanded n edges ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) (qh - 1 ) )
.

Definition bfs_type_entail_wit_8_1_split_goal_4 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (BfsCore n edges goods c ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
.

Definition bfs_type_entail_wit_8_1_split_goal_5 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  ((((Znth e nx 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth e nx 0)) (tlst) (0))) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0)) < 0)) -> ((qt + 1 ) < n))
.

Definition bfs_type_entail_wit_8_1_split_goal_6 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (((Znth e nx 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth e nx 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth e nx 0)) (tlst) (0)) <= n)))
.

Definition bfs_type_entail_wit_8_1_split_goal_7 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (((@Zlength Z) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)))) = 100005)
.

Definition bfs_type_entail_wit_8_1_split_goal_8 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  ((Znth e nx 0) < (2 * m ))
.

Definition bfs_type_entail_wit_8_1_split_goal_9 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  ((-1) <= (Znth e nx 0))
.

Definition bfs_type_entail_wit_8_1_split_goal_10 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (((@Znth Z) (u) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0)) <= (n - 1 ))
.

Definition bfs_type_entail_wit_8_1_split_goal_11 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (0 <= ((@Znth Z) (u) (((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl))) (0)))
.

Definition bfs_type_entail_wit_8_1_split_goal_12 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (u = ((@Znth Z) ((qh - 1 )) (((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z)))))) (0)))
.

Definition bfs_type_entail_wit_8_1_split_goal_13 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  ((qt + 1 ) = ((@Zlength Z) (((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))))))
.

Definition bfs_type_entail_wit_8_2 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q_2))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q_2) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl_2) (0))) ”
  &&  “ (((@Znth Z) (u) (dl_2) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= (Znth e nx 0)) ”
  &&  “ ((Znth e nx 0) < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (((Znth e nx 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth e nx 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth e nx 0)) (tlst) (0)) <= n))) ”
  &&  “ ((((Znth e nx 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth e nx 0)) (tlst) (0))) (dl_2) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q_2 dl_2 ) ”
  &&  “ (BfsExpanded n edges Q_2 dl_2 (qh - 1 ) ) ”
  &&  “ (BfsBounded Q_2 dl_2 (((@Znth Z) (u) (dl_2) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q_2 dl_2 u (Znth e nx 0) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  TT && emp 
|--
  “ (BfsScan m edges nx tlst Q dl u (Znth e nx 0) ) ”
  &&  “ ((((Znth e nx 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth e nx 0)) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (((Znth e nx 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth e nx 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth e nx 0)) (tlst) (0)) <= n))) ”
  &&  “ ((Znth e nx 0) < (2 * m )) ”
  &&  “ ((-1) <= (Znth e nx 0)) ”
  &&  emp
).

Definition bfs_type_entail_wit_8_2_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (BfsScan m edges nx tlst Q dl u (Znth e nx 0) )
.

Definition bfs_type_entail_wit_8_2_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  ((((Znth e nx 0) <> (-1)) /\ (((@Znth Z) (((@Znth Z) ((Znth e nx 0)) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))
.

Definition bfs_type_entail_wit_8_2_split_goal_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (((Znth e nx 0) <> (-1)) -> ((1 <= ((@Znth Z) ((Znth e nx 0)) (tlst) (0))) /\ (((@Znth Z) ((Znth e nx 0)) (tlst) (0)) <= n)))
.

Definition bfs_type_entail_wit_8_2_split_goal_4 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  ((Znth e nx 0) < (2 * m ))
.

Definition bfs_type_entail_wit_8_2_split_goal_5 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  ((-1) <= (Znth e nx 0))
.

Definition bfs_type_entail_wit_9 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH21 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : (((@Zlength Z) (dl)) = 100005)) (PreH25 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH26 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl )) (PreH28 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH29 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH30 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  EX (dl_2: (@list Z))  (Q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (0 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q_2))) ”
  &&  “ (qt <= n) ”
  &&  “ (((@Zlength Z) (dl_2)) = 100005) ”
  &&  “ (BfsCore n edges goods c Q_2 dl_2 ) ”
  &&  “ (BfsExpanded n edges Q_2 dl_2 qh ) ”
  &&  “ ((qh < qt) -> (BfsBounded Q_2 dl_2 (((@Znth Z) (((@Znth Z) (qh) (Q_2) (0))) (dl_2) (0)) + 1 ) )) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q_2 )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl_2 )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH21 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : (((@Zlength Z) (dl)) = 100005)) (PreH25 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH26 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl )) (PreH28 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH29 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH30 : (BfsScan m edges nx tlst Q dl u e )),
  TT && emp 
|--
  “ ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) )) ”
  &&  “ (BfsExpanded n edges Q dl qh ) ”
  &&  emp
).

Definition bfs_type_entail_wit_9_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH21 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : (((@Zlength Z) (dl)) = 100005)) (PreH25 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH26 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl )) (PreH28 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH29 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH30 : (BfsScan m edges nx tlst Q dl u e )),
  ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))
.

Definition bfs_type_entail_wit_9_split_goal_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH21 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : (((@Zlength Z) (dl)) = 100005)) (PreH25 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH26 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl )) (PreH28 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH29 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH30 : (BfsScan m edges nx tlst Q dl u e )),
  (BfsExpanded n edges Q dl qh )
.

Definition bfs_type_return_wit_1 :=
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  EX (dist_after: (@list Z)) ,
  “ (((@Zlength Z) (dist_after)) = 100005) ”
  &&  “ (BfsRowResult n edges goods c dist_after ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dist_after )
) \/
(
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ (BfsRowResult n edges goods c dl ) ”
  &&  (IntArray.undef_full ( &( "queue_" ) ) n )
).

Definition bfs_type_return_wit_1_split_goal_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ (BfsRowResult n edges goods c dl ) ”
.

Definition bfs_type_return_wit_1_split_goal_spatial :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (c: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh >= qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  (IntArray.undef_full ( &( "queue_" ) ) n )
.

Definition bfs_type_partial_solve_wit_1 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (((@Zlength Z) (dl)) = 100005)) (PreH16 : forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1)))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ forall (w : Z), (((1 <= w) /\ (w < v)) -> (((@Znth Z) (w) (dl) (0)) = (-1))) ”
  &&  (((dist + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist v 0 100005 dl )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
.

Definition bfs_type_partial_solve_wit_2 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= v)) (PreH14 : (v <= (n + 1 ))) (PreH15 : (qh = 0)) (PreH16 : (0 <= qt)) (PreH17 : (qt = ((@Zlength Z) (Q)))) (PreH18 : (qt <= (v - 1 ))) (PreH19 : (((@Zlength Z) (dl)) = 100005)) (PreH20 : (BfsInit n goods c Q dl v )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (qh = 0) ”
  &&  “ (0 <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= (v - 1 )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ (BfsInit n goods c Q dl v ) ”
  &&  (((a + (v * sizeof(INT)))) # Int  |-> (Znth (v - 1 ) goods 0))
  **  (IntArray.missing_i a v 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
.

Definition bfs_type_partial_solve_wit_3 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ ((Znth (v - 1 ) goods 0) = c) ”
  &&  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (qh = 0) ”
  &&  “ (0 <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= (v - 1 )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ (BfsInit n goods c Q dl v ) ”
  &&  (((dist + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist v 0 100005 dl )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
.

Definition bfs_type_partial_solve_wit_4 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (v: Z) (qh: Z) (qt: Z)  (PreH1 : ((Znth (v - 1 ) goods 0) = c)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= v)) (PreH15 : (v <= (n + 1 ))) (PreH16 : (qh = 0)) (PreH17 : (0 <= qt)) (PreH18 : (qt = ((@Zlength Z) (Q)))) (PreH19 : (qt <= (v - 1 ))) (PreH20 : (((@Zlength Z) (dl)) = 100005)) (PreH21 : (BfsInit n goods c Q dl v )),
  (IntArray.full dist 100005 ((@replace_Znth Z) (v) (0) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ ((Znth (v - 1 ) goods 0) = c) ”
  &&  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (qh = 0) ”
  &&  “ (0 <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= (v - 1 )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ (BfsInit n goods c Q dl v ) ”
  &&  (((( &( "queue_" ) ) + (qt * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) (v) (0) (dl)) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
.

Definition bfs_type_partial_solve_wit_5 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z)  (PreH1 : (qh < qt)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (0 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (((@Zlength Z) (dl)) = 100005)) (PreH18 : (BfsCore n edges goods c Q dl )) (PreH19 : (BfsExpanded n edges Q dl qh )) (PreH20 : ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) ))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (qh < qt) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (0 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl qh ) ”
  &&  “ ((qh < qt) -> (BfsBounded Q dl (((@Znth Z) (((@Znth Z) (qh) (Q) (0))) (dl) (0)) + 1 ) )) ”
  &&  (((( &( "queue_" ) ) + (qh * sizeof(INT)))) # Int  |-> (Znth (qh - 0 ) Q 0))
  **  (IntArray.missing_i ( &( "queue_" ) ) qh 0 qt Q )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
.

Definition bfs_type_partial_solve_wit_6 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (n = ((@Zlength Z) (goods)))) (PreH8 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH9 : (AdjBuild n m edges hd nx tlst )) (PreH10 : (NxtRange m nx )) (PreH11 : (ArcToRange n m tlst )) (PreH12 : (1 <= qh)) (PreH13 : (qh <= qt)) (PreH14 : (qt = ((@Zlength Z) (Q)))) (PreH15 : (qt <= n)) (PreH16 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH20 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH21 : (((@Zlength Z) (dl)) = 100005)) (PreH22 : (BfsCore n edges goods c Q dl )) (PreH23 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH24 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  (((( &( "head_" ) ) + (u * sizeof(INT)))) # Int  |-> (Znth (u - 1 ) hd 0))
  **  (IntArray.missing_i ( &( "head_" ) ) u 1 (n + 1 ) hd )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
.

Definition bfs_type_partial_solve_wit_7 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH21 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : (((@Zlength Z) (dl)) = 100005)) (PreH25 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH26 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl )) (PreH28 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH29 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH30 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n))) ”
  &&  “ (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q dl u e ) ”
  &&  (((( &( "to_" ) ) + (e * sizeof(INT)))) # Int  |-> (Znth e tlst 0))
  **  (IntArray.missing_i ( &( "to_" ) ) e 0 (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
.

Definition bfs_type_partial_solve_wit_8 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (n = ((@Zlength Z) (goods)))) (PreH9 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (AdjBuild n m edges hd nx tlst )) (PreH11 : (NxtRange m nx )) (PreH12 : (ArcToRange n m tlst )) (PreH13 : (1 <= qh)) (PreH14 : (qh <= qt)) (PreH15 : (qt = ((@Zlength Z) (Q)))) (PreH16 : (qt <= n)) (PreH17 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH18 : (1 <= u)) (PreH19 : (u <= n)) (PreH20 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH21 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : (((@Zlength Z) (dl)) = 100005)) (PreH25 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH26 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH27 : (BfsCore n edges goods c Q dl )) (PreH28 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH29 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH30 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
  **  (IntArray.full dist 100005 dl )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n))) ”
  &&  “ (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q dl u e ) ”
  &&  (((dist + ((Znth e tlst 0) * sizeof(INT)))) # Int  |-> (Znth (Znth e tlst 0) dl 0))
  **  (IntArray.missing_i dist (Znth e tlst 0) 0 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
.

Definition bfs_type_partial_solve_wit_9 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ ((Znth (Znth e tlst 0) dl 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n))) ”
  &&  “ (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q dl u e ) ”
  &&  (((dist + (u * sizeof(INT)))) # Int  |-> (Znth u dl 0))
  **  (IntArray.missing_i dist u 0 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
.

Definition bfs_type_partial_solve_wit_10 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ ((Znth (Znth e tlst 0) dl 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n))) ”
  &&  “ (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q dl u e ) ”
  &&  (((dist + ((Znth e tlst 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist (Znth e tlst 0) 0 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
.

Definition bfs_type_partial_solve_wit_11 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full dist 100005 ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ ((Znth (Znth e tlst 0) dl 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n))) ”
  &&  “ (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q dl u e ) ”
  &&  (((( &( "queue_" ) ) + (qt * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
.

Definition bfs_type_partial_solve_wit_12 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
|--
  “ ((Znth (Znth e tlst 0) dl 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n))) ”
  &&  “ (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q dl u e ) ”
  &&  (((( &( "nxt_" ) ) + (e * sizeof(INT)))) # Int  |-> (Znth e nx 0))
  **  (IntArray.missing_i ( &( "nxt_" ) ) e 0 (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 (qt + 1 ) ((@app Z) (Q) (((@cons Z) ((Znth e tlst 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_" ) ) (qt + 1 ) n )
  **  (IntArray.full dist 100005 ((@replace_Znth Z) ((Znth e tlst 0)) (((Znth u dl 0) + 1 )) (dl)) )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
.

Definition bfs_type_partial_solve_wit_13 :=
forall (m: Z) (edges: (@list (Z * Z))) (goods: (@list Z)) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (n: Z) (a: Z) (c: Z) (dist: Z) (dl: (@list Z)) (Q: (@list Z)) (qh: Z) (qt: Z) (u: Z) (e: Z)  (PreH1 : ((Znth (Znth e tlst 0) dl 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (n = ((@Zlength Z) (goods)))) (PreH10 : (m = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (AdjBuild n m edges hd nx tlst )) (PreH12 : (NxtRange m nx )) (PreH13 : (ArcToRange n m tlst )) (PreH14 : (1 <= qh)) (PreH15 : (qh <= qt)) (PreH16 : (qt = ((@Zlength Z) (Q)))) (PreH17 : (qt <= n)) (PreH18 : (u = ((@Znth Z) ((qh - 1 )) (Q) (0)))) (PreH19 : (1 <= u)) (PreH20 : (u <= n)) (PreH21 : (0 <= ((@Znth Z) (u) (dl) (0)))) (PreH22 : (((@Znth Z) (u) (dl) (0)) <= (n - 1 ))) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : (((@Zlength Z) (dl)) = 100005)) (PreH26 : ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n)))) (PreH27 : (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n))) (PreH28 : (BfsCore n edges goods c Q dl )) (PreH29 : (BfsExpanded n edges Q dl (qh - 1 ) )) (PreH30 : (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) )) (PreH31 : (BfsScan m edges nx tlst Q dl u e )),
  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
|--
  “ ((Znth (Znth e tlst 0) dl 0) >= 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (AdjBuild n m edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (1 <= qh) ”
  &&  “ (qh <= qt) ”
  &&  “ (qt = ((@Zlength Z) (Q))) ”
  &&  “ (qt <= n) ”
  &&  “ (u = ((@Znth Z) ((qh - 1 )) (Q) (0))) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (0 <= ((@Znth Z) (u) (dl) (0))) ”
  &&  “ (((@Znth Z) (u) (dl) (0)) <= (n - 1 )) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (((@Zlength Z) (dl)) = 100005) ”
  &&  “ ((e <> (-1)) -> ((1 <= ((@Znth Z) (e) (tlst) (0))) /\ (((@Znth Z) (e) (tlst) (0)) <= n))) ”
  &&  “ (((e <> (-1)) /\ (((@Znth Z) (((@Znth Z) (e) (tlst) (0))) (dl) (0)) < 0)) -> (qt < n)) ”
  &&  “ (BfsCore n edges goods c Q dl ) ”
  &&  “ (BfsExpanded n edges Q dl (qh - 1 ) ) ”
  &&  “ (BfsBounded Q dl (((@Znth Z) (u) (dl) (0)) + 1 ) ) ”
  &&  “ (BfsScan m edges nx tlst Q dl u e ) ”
  &&  (((( &( "nxt_" ) ) + (e * sizeof(INT)))) # Int  |-> (Znth e nx 0))
  **  (IntArray.missing_i ( &( "nxt_" ) ) e 0 (2 * m ) nx )
  **  (IntArray.full dist 100005 dl )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "queue_" ) ) 0 qt Q )
  **  (IntArray.undef_seg ( &( "queue_" ) ) qt n )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (tree_edges)))) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH18 : forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_before inhabitant))) = 100005))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_seg ( &( "head_" ) ) 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (v + 1 ) ((@app Z) (hd0) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "head_" ) ) (v + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (v + 1 ) ((@app Z) (hd0) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "head_" ) ) (v + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 v hd0 )
  **  (IntArray.undef_seg ( &( "head_" ) ) v (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_5 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 v hd0 )
  **  (IntArray.undef_seg ( &( "head_" ) ) v (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 v hd0 )
  **  (IntArray.undef_seg ( &( "head_" ) ) v (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  ((( &( "e" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition solver_safety_wit_8 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  ((( &( "e" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_v 0) - 1 )) (((2 * i ) + 1 )) (((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)))) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_v 0) - 1 )) (((2 * i ) + 1 )) (((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)))) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z) (dist_after: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst )) (PreH25 : (NxtRange m nx )) (PreH26 : (ArcToRange n m tlst )) (PreH27 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 dist_after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z) (dist_after: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst )) (PreH25 : (NxtRange m nx )) (PreH26 : (ArcToRange n m tlst )) (PreH27 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 dist_after )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (((@Zlength Z) (hd)) = n)) (PreH20 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH21 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH22 : (AdjBuild n m tree_edges hd nx tlst )) (PreH23 : (NxtRange m nx )) (PreH24 : (ArcToRange n m tlst )) (PreH25 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH26 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 (Znth c rows inhabitant) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Z) (out)) = 0)) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH24 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ False ”
.

Definition solver_safety_wit_23 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Z) (out)) = 0)) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH24 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1 ) )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tmpl: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH25 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH28 : (((@Zlength Z) (tmpl)) = k)),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k tmpl )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray.seg ( &( "tmp_" ) ) 0 ((c - 1 ) + 1 ) ((@app Z) (tp) (((@cons Z) (((@Znth Z) (v) ((Znth c rows inhabitant)) (0))) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) ((c - 1 ) + 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray.seg ( &( "tmp_" ) ) 0 ((c - 1 ) + 1 ) ((@app Z) (tp) (((@cons Z) (((@Znth Z) (v) ((Znth c rows inhabitant)) (0))) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) ((c - 1 ) + 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (c - 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ ((c - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c - 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (c - 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (1 <= v)) (PreH18 : (v <= n)) (PreH19 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH24 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH27 : (TmpPrefix n tree_edges goods v tp k )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k tp )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (l1: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Permutation tp l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH22 : (((@Zlength Z) (hd)) = n)) (PreH23 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH24 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH25 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH26 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH29 : (TmpPrefix n tree_edges goods v tp k )),
  ((( &( "sum" ) )) # Int64  |->_)
  **  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_31 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (l1: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Permutation tp l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH22 : (((@Zlength Z) (hd)) = n)) (PreH23 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH24 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH25 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH26 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH29 : (TmpPrefix n tree_edges goods v tp k )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int64  |-> 0)
  **  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_32 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum + (Znth i l1 0) ))
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum + (Znth i l1 0) ))
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ ((sum + (Znth i l1 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (sum + (Znth i l1 0) )) ”
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ ((sum + (Znth i l1 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (sum + (Znth i l1 0) )) ”
).

Definition solver_safety_wit_34_split_goal_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ ((sum + (Znth i l1 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_34_split_goal_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ ((INT64_MIN) <= (sum + (Znth i l1 0) )) ”
.

Definition solver_safety_wit_35 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (Int64Array.seg cost 1 (v + 1 ) ((@app Z) (out) (((@cons Z) (sum) ((@nil Z))))) )
  **  (Int64Array.undef_seg cost (v + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (Int64Array.seg cost 1 (v + 1 ) ((@app Z) (out) (((@cons Z) (sum) ((@nil Z))))) )
  **  (Int64Array.undef_seg cost (v + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (tree_edges)))) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH18 : forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_before inhabitant))) = 100005))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_seg ( &( "head_" ) ) 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  EX (hd0: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (hd0)) = (1 - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (1 - 1 ))) -> ((Znth j hd0 0) = (-1))) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 1 hd0 )
  **  (IntArray.undef_seg ( &( "head_" ) ) 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (tree_edges)))) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH18 : forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_before inhabitant))) = 100005))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (1 - 1 ))) -> ((Znth j (@nil Z) 0) = (-1))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (1 - 1 )) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (tree_edges)))) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH18 : forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_before inhabitant))) = 100005))),
  forall (j : Z), (((0 <= j) /\ (j < (1 - 1 ))) -> ((Znth j (@nil Z) 0) = (-1)))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (tree_edges)))) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH18 : forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_before inhabitant))) = 100005))),
  (((@Zlength Z) ((@nil Z))) = (1 - 1 ))
.

Definition solver_entail_wit_2 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (v + 1 ) ((@app Z) (hd0) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "head_" ) ) (v + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  EX (hd0_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (hd0_2)) = ((v + 1 ) - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((v + 1 ) - 1 ))) -> ((Znth j hd0_2 0) = (-1))) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (v + 1 ) hd0_2 )
  **  (IntArray.undef_seg ( &( "head_" ) ) (v + 1 ) (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((v + 1 ) - 1 ))) -> ((Znth j ((@app Z) (hd0) (((@cons Z) ((-1)) ((@nil Z))))) 0) = (-1))) ”
  &&  “ (((@Zlength Z) (((@app Z) (hd0) (((@cons Z) ((-1)) ((@nil Z))))))) = ((v + 1 ) - 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  forall (j : Z), (((0 <= j) /\ (j < ((v + 1 ) - 1 ))) -> ((Znth j ((@app Z) (hd0) (((@cons Z) ((-1)) ((@nil Z))))) 0) = (-1)))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (((@Zlength Z) (((@app Z) (hd0) (((@cons Z) ((-1)) ((@nil Z))))))) = ((v + 1 ) - 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 v hd0 )
  **  (IntArray.undef_seg ( &( "head_" ) ) v (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  EX (hd: (@list Z))  (nx: (@list Z))  (tlst: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ ((0 < m) -> ((((1 <= (Znth 0 edge_u 0)) /\ ((Znth 0 edge_u 0) <= n)) /\ (1 <= (Znth 0 edge_v 0))) /\ ((Znth 0 edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * 0 )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * 0 )) ”
  &&  “ (AdjBuild n 0 tree_edges hd nx tlst ) ”
  &&  “ (NxtRange 0 nx ) ”
  &&  “ (ArcToRange n 0 tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * 0 ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * 0 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * 0 ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * 0 ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 v hd0 )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
|--
  EX (hd: (@list Z))  (nx: (@list Z))  (tlst: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ ((0 < m) -> ((((1 <= (Znth 0 edge_u 0)) /\ ((Znth 0 edge_u 0) <= n)) /\ (1 <= (Znth 0 edge_v 0))) /\ ((Znth 0 edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * 0 )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * 0 )) ”
  &&  “ (AdjBuild n 0 tree_edges hd nx tlst ) ”
  &&  “ (NxtRange 0 nx ) ”
  &&  “ (ArcToRange n 0 tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * 0 ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * 0 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * 0 ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * 0 ) (2 * m ) )
).

Definition solver_entail_wit_4 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_v 0) - 1 )) (((2 * i ) + 1 )) (((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)))) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (((i + 1 ) < m) -> ((((1 <= (Znth (i + 1 ) edge_u 0)) /\ ((Znth (i + 1 ) edge_u 0) <= n)) /\ (1 <= (Znth (i + 1 ) edge_v 0))) /\ ((Znth (i + 1 ) edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * (i + 1 ) )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * (i + 1 ) )) ”
  &&  “ (AdjBuild n (i + 1 ) tree_edges hd_2 nx_2 tlst_2 ) ”
  &&  “ (NxtRange (i + 1 ) nx_2 ) ”
  &&  “ (ArcToRange n (i + 1 ) tlst_2 ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * (i + 1 ) ) nx_2 )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * (i + 1 ) ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * (i + 1 ) ) tlst_2 )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * (i + 1 ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
|--
  EX (nx_2: (@list Z))  (tlst_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (((i + 1 ) < m) -> ((((1 <= (Znth (i + 1 ) edge_u 0)) /\ ((Znth (i + 1 ) edge_u 0) <= n)) /\ (1 <= (Znth (i + 1 ) edge_v 0))) /\ ((Znth (i + 1 ) edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i edge_v 0) - 1 )) (((2 * i ) + 1 )) (((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)))))) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * (i + 1 ) )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * (i + 1 ) )) ”
  &&  “ (AdjBuild n (i + 1 ) tree_edges ((@replace_Znth Z) (((Znth i edge_v 0) - 1 )) (((2 * i ) + 1 )) (((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)))) nx_2 tlst_2 ) ”
  &&  “ (NxtRange (i + 1 ) nx_2 ) ”
  &&  “ (ArcToRange n (i + 1 ) tlst_2 ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * (i + 1 ) ) nx_2 )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * (i + 1 ) ) tlst_2 )
).

Definition solver_entail_wit_5 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows: (@list (@list Z))) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (AdjBuild n m tree_edges hd_2 nx_2 tlst_2 ) ”
  &&  “ (NxtRange m nx_2 ) ”
  &&  “ (ArcToRange n m tlst_2 ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows 1 ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  TT && emp 
|--
  “ (BfsRows n tree_edges goods dist_before 1 ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (AdjBuild n m tree_edges hd nx tlst ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (BfsRows n tree_edges goods dist_before 1 )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (ArcToRange n m tlst )
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (NxtRange m nx )
.

Definition solver_entail_wit_5_split_goal_4 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (AdjBuild n m tree_edges hd nx tlst )
.

Definition solver_entail_wit_6 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (AdjBuild n m tree_edges hd_2 nx_2 tlst_2 ) ”
  &&  “ (NxtRange m nx_2 ) ”
  &&  “ (ArcToRange n m tlst_2 ) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 c ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows_2 )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 (Znth c rows_2 inhabitant) )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (AdjBuild n m tree_edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 c ) ”
  &&  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows_2 )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 (Znth c rows_2 inhabitant) )
).

Definition solver_entail_wit_7 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z) (dist_after: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst )) (PreH25 : (NxtRange m nx )) (PreH26 : (ArcToRange n m tlst )) (PreH27 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 dist_after )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z))) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (AdjBuild n m tree_edges hd_2 nx_2 tlst_2 ) ”
  &&  “ (NxtRange m nx_2 ) ”
  &&  “ (ArcToRange n m tlst_2 ) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (c + 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z) (dist_after: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dist_after)) = 100005)) (PreH2 : (BfsRowResult n tree_edges goods c dist_after )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= c)) (PreH20 : (c <= k)) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (AdjBuild n m tree_edges hd nx tlst )) (PreH25 : (NxtRange m nx )) (PreH26 : (ArcToRange n m tlst )) (PreH27 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH29 : (BfsRows n tree_edges goods rows c )),
  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 dist_after )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
|--
  EX (rows_2: (@list (@list Z))) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (AdjBuild n m tree_edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (c + 1 ) ) ”
  &&  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
).

Definition solver_entail_wit_8 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (out)) = 0) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (1 - 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 1 out )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  TT && emp 
|--
  “ (OutPrefix n s tree_edges goods (@nil Z) (1 - 1 ) ) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  (OutPrefix n s tree_edges goods (@nil Z) (1 - 1 ) )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  (BfsRows n tree_edges goods rows (k + 1 ) )
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= c)) (PreH19 : (c <= (k + 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (AdjBuild n m tree_edges hd nx tlst )) (PreH24 : (NxtRange m nx )) (PreH25 : (ArcToRange n m tlst )) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows c )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_9_1 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Z) (out)) = 0)) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH24 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1 ) )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out_2: (@list Z))  (tp: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out_2)) = (v - 1 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out_2 (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp)) = (1 - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp (1 - 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out_2 )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (1 - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (1 - 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (v = 1)) (PreH19 : (((@Zlength Z) (out)) = 0)) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH24 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1 ) )),
  (IntArray.undef_full ( &( "tmp_" ) ) k )
|--
  EX (tp: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp)) = (1 - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp (1 - 1 ) ) ”
  &&  (IntArray.seg ( &( "tmp_" ) ) 0 (1 - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (1 - 1 ) k )
).

Definition solver_entail_wit_9_2 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tmpl: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH25 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH28 : (((@Zlength Z) (tmpl)) = k)),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k tmpl )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out_2: (@list Z))  (tp: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out_2)) = (v - 1 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out_2 (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp)) = (1 - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp (1 - 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out_2 )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (1 - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (1 - 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tmpl: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH25 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH28 : (((@Zlength Z) (tmpl)) = k)),
  (IntArray.full ( &( "tmp_" ) ) k tmpl )
|--
  EX (tp: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp)) = (1 - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp (1 - 1 ) ) ”
  &&  (IntArray.seg ( &( "tmp_" ) ) 0 (1 - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (1 - 1 ) k )
).

Definition solver_entail_wit_10 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray.seg ( &( "tmp_" ) ) 0 ((c - 1 ) + 1 ) ((@app Z) (tp) (((@cons Z) (((@Znth Z) (v) ((Znth c rows inhabitant)) (0))) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) ((c - 1 ) + 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out_2: (@list Z))  (tp_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out_2)) = (v - 1 )) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out_2 (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp_2)) = ((c + 1 ) - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp_2 ((c + 1 ) - 1 ) ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out_2 )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 ((c + 1 ) - 1 ) tp_2 )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) ((c + 1 ) - 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray.seg ( &( "tmp_" ) ) 0 ((c - 1 ) + 1 ) ((@app Z) (tp) (((@cons Z) (((@Znth Z) (v) ((Znth c rows inhabitant)) (0))) ((@nil Z))))) )
|--
  EX (tp_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (1 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp_2)) = ((c + 1 ) - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp_2 ((c + 1 ) - 1 ) ) ”
  &&  (IntArray.seg ( &( "tmp_" ) ) 0 ((c + 1 ) - 1 ) tp_2 )
).

Definition solver_entail_wit_11 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (c - 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out_2: (@list Z))  (tp_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out_2)) = (v - 1 )) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out_2 (v - 1 ) ) ”
  &&  “ (TmpPrefix n tree_edges goods v tp_2 k ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out_2 )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k tp_2 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c > k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
|--
  EX (tp_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (TmpPrefix n tree_edges goods v tp_2 k ) ”
  &&  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k tp_2 )
).

Definition solver_entail_wit_12 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (l1: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Permutation tp l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH22 : (((@Zlength Z) (hd)) = n)) (PreH23 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH24 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH25 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH26 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH29 : (TmpPrefix n tree_edges goods v tp k )),
  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k l1 )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out_2: (@list Z))  (l1_2: (@list Z))  (tp0: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out_2)) = (v - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= s) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out_2 (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (l1_2)) = k) ”
  &&  “ (mono_nondec l1_2 ) ”
  &&  “ (((@Zlength Z) (tp0)) = k) ”
  &&  “ (TmpPrefix n tree_edges goods v tp0 k ) ”
  &&  “ (Permutation tp0 l1_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1_2 0)) /\ ((Znth j l1_2 0) <= (n - 1 )))) ”
  &&  “ (0 = (ZSum (((@sublist Z) (0) (0) (l1_2))))) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out_2 )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1_2 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (l1: (@list Z))  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Permutation tp l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (Pre k s tree_edges goods )) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (1 <= s)) (PreH9 : (s <= k)) (PreH10 : (k <= 100)) (PreH11 : (k <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH14 : (n = ((@Zlength Z) (goods)))) (PreH15 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH16 : (((@Zlength Z) (edge_u)) = m)) (PreH17 : (((@Zlength Z) (edge_v)) = m)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH22 : (((@Zlength Z) (hd)) = n)) (PreH23 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH24 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH25 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH26 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH28 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH29 : (TmpPrefix n tree_edges goods v tp k )),
  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k l1 )
|--
  EX (l1_2: (@list Z))  (tp0: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= s) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (l1_2)) = k) ”
  &&  “ (mono_nondec l1_2 ) ”
  &&  “ (((@Zlength Z) (tp0)) = k) ”
  &&  “ (TmpPrefix n tree_edges goods v tp0 k ) ”
  &&  “ (Permutation tp0 l1_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1_2 0)) /\ ((Znth j l1_2 0) <= (n - 1 )))) ”
  &&  “ (0 = (ZSum (((@sublist Z) (0) (0) (l1_2))))) ”
  &&  (IntArray.full ( &( "tmp_" ) ) k l1_2 )
).

Definition solver_entail_wit_13 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out_2: (@list Z))  (l1_2: (@list Z))  (tp0_2: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out_2)) = (v - 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= s) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out_2 (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (l1_2)) = k) ”
  &&  “ (mono_nondec l1_2 ) ”
  &&  “ (((@Zlength Z) (tp0_2)) = k) ”
  &&  “ (TmpPrefix n tree_edges goods v tp0_2 k ) ”
  &&  “ (Permutation tp0_2 l1_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1_2 0)) /\ ((Znth j l1_2 0) <= (n - 1 )))) ”
  &&  “ ((sum + (Znth i l1 0) ) = (ZSum (((@sublist Z) (0) ((i + 1 )) (l1_2))))) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out_2 )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1_2 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  TT && emp 
|--
  “ ((sum + (Znth i l1 0) ) = (ZSum (((@sublist Z) (0) ((i + 1 )) (l1))))) ”
  &&  “ (Permutation l1 l1 ) ”
  &&  “ (TmpPrefix n tree_edges goods v l1 k ) ”
  &&  emp
).

Definition solver_entail_wit_13_split_goal_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  ((sum + (Znth i l1 0) ) = (ZSum (((@sublist Z) (0) ((i + 1 )) (l1)))))
.

Definition solver_entail_wit_13_split_goal_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (Permutation l1 l1 )
.

Definition solver_entail_wit_13_split_goal_3 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (TmpPrefix n tree_edges goods v l1 k )
.

Definition solver_entail_wit_14 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (Int64Array.seg cost 1 (v + 1 ) ((@app Z) (out) (((@cons Z) (sum) ((@nil Z))))) )
  **  (Int64Array.undef_seg cost (v + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (hd_2: (@list Z))  (nx_2: (@list Z))  (tlst_2: (@list Z))  (rows_2: (@list (@list Z)))  (out_2: (@list Z))  (tmpl: (@list Z)) ,
  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (2 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (out_2)) = ((v + 1 ) - 1 )) ”
  &&  “ (((@Zlength Z) (hd_2)) = n) ”
  &&  “ (((@Zlength Z) (nx_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst_2)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows_2)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows_2 inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows_2 (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out_2 ((v + 1 ) - 1 ) ) ”
  &&  “ (((@Zlength Z) (tmpl)) = k) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 (v + 1 ) out_2 )
  **  (Int64Array.undef_seg cost (v + 1 ) (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd_2 )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx_2 )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst_2 )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k tmpl )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows_2 )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  TT && emp 
|--
  “ (OutPrefix n s tree_edges goods ((@app Z) (out) (((@cons Z) (sum) ((@nil Z))))) ((v + 1 ) - 1 ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (out) (((@cons Z) (sum) ((@nil Z))))))) = ((v + 1 ) - 1 )) ”
  &&  emp
).

Definition solver_entail_wit_14_split_goal_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (OutPrefix n s tree_edges goods ((@app Z) (out) (((@cons Z) (sum) ((@nil Z))))) ((v + 1 ) - 1 ) )
.

Definition solver_entail_wit_14_split_goal_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (((@Zlength Z) (((@app Z) (out) (((@cons Z) (sum) ((@nil Z))))))) = ((v + 1 ) - 1 ))
.

Definition solver_return_wit_1 :=
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tmpl: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH25 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH28 : (((@Zlength Z) (tmpl)) = k)),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k tmpl )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  EX (out_2: (@list Z))  (head_after: (@list Z))  (nxt_after: (@list Z))  (to_after: (@list Z))  (tmp_after: (@list Z))  (dist_after: (@list (@list Z))) ,
  “ (Spec k s tree_edges goods out_2 ) ”
  &&  “ (((@Zlength Z) (out_2)) = n) ”
  &&  “ (((@Zlength (@list Z)) (dist_after)) = 105) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c dist_after inhabitant))) = 100005)) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 (n + 1 ) out_2 )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) head_after )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nxt_after )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) to_after )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k tmp_after )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_after )
) \/
(
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tmpl: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v > n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (2 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH24 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH25 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH26 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH27 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH28 : (((@Zlength Z) (tmpl)) = k)),
  (Int64Array.seg cost 1 v out )
|--
  EX (out_2: (@list Z)) ,
  “ (Spec k s tree_edges goods out_2 ) ”
  &&  “ (((@Zlength Z) (out_2)) = n) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 105)) -> (((@Zlength Z) ((Znth c rows inhabitant))) = 100005)) ”
  &&  (Int64Array.seg cost 1 (n + 1 ) out_2 )
).

Definition solver_partial_solve_wit_1 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd0: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (v <= n)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= (n + 1 ))) (PreH20 : (((@Zlength Z) (hd0)) = (v - 1 ))) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1)))) (PreH22 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH23 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 v hd0 )
  **  (IntArray.undef_seg ( &( "head_" ) ) v (n + 1 ) )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (v <= n) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (hd0)) = (v - 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (v - 1 ))) -> ((Znth j hd0 0) = (-1))) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "head_" ) ) + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "head_" ) ) (v + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 v hd0 )
  **  (IntArray.undef_full ( &( "nxt_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "to_" ) ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_2 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((ev + (i * sizeof(INT)))) # Int  |-> (Znth i edge_v 0))
  **  (IntArray.missing_i ev i 0 m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_3 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_seg ( &( "to_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "to_" ) ) + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (2 * i ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_4 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((eu + (i * sizeof(INT)))) # Int  |-> (Znth i edge_u 0))
  **  (IntArray.missing_i eu i 0 m edge_u )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_5 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_u 0) * sizeof(INT)))) # Int  |-> (Znth ((Znth i edge_u 0) - 1 ) hd 0))
  **  (IntArray.missing_i ( &( "head_" ) ) (Znth i edge_u 0) 1 (n + 1 ) hd )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_6 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (2 * i ) (2 * m ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "nxt_" ) ) + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (2 * i ) nx )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_7 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((eu + (i * sizeof(INT)))) # Int  |-> (Znth i edge_u 0))
  **  (IntArray.missing_i eu i 0 m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_8 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_u 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "head_" ) ) (Znth i edge_u 0) 1 (n + 1 ) hd )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_9 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((eu + (i * sizeof(INT)))) # Int  |-> (Znth i edge_u 0))
  **  (IntArray.missing_i eu i 0 m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_10 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "to_" ) ) + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z))))) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_11 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((ev + (i * sizeof(INT)))) # Int  |-> (Znth i edge_v 0))
  **  (IntArray.missing_i ev i 0 m edge_v )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_12 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_v 0) * sizeof(INT)))) # Int  |-> (Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0))
  **  (IntArray.missing_i ( &( "head_" ) ) (Znth i edge_v 0) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_13 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "nxt_" ) ) + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 ((2 * i ) + 1 ) ((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z))))) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_14 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((ev + (i * sizeof(INT)))) # Int  |-> (Znth i edge_v 0))
  **  (IntArray.missing_i ev i 0 m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_15 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (dist_before: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < m)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n)))) (PreH21 : (((@Zlength Z) (hd)) = n)) (PreH22 : (((@Zlength Z) (nx)) = (2 * i ))) (PreH23 : (((@Zlength Z) (tlst)) = (2 * i ))) (PreH24 : (AdjBuild n i tree_edges hd nx tlst )) (PreH25 : (NxtRange i nx )) (PreH26 : (ArcToRange n i tlst )) (PreH27 : (((@Zlength (@list Z)) (dist_before)) = 105)) (PreH28 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005))),
  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
|--
  “ (i < m) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> ((((1 <= (Znth i edge_u 0)) /\ ((Znth i edge_u 0) <= n)) /\ (1 <= (Znth i edge_v 0))) /\ ((Znth i edge_v 0) <= n))) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * i )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * i )) ”
  &&  “ (AdjBuild n i tree_edges hd nx tlst ) ”
  &&  “ (NxtRange i nx ) ”
  &&  “ (ArcToRange n i tlst ) ”
  &&  “ (((@Zlength (@list Z)) (dist_before)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc dist_before inhabitant))) = 100005)) ”
  &&  (((( &( "head_" ) ) + ((Znth i edge_v 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "head_" ) ) (Znth i edge_v 0) 1 (n + 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) )
  **  (IntArray.full ev m edge_v )
  **  (IntArray.seg ( &( "nxt_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (nx) (((@cons Z) ((Znth ((Znth i edge_u 0) - 1 ) hd 0)) ((@nil Z)))))) (((@cons Z) ((Znth ((Znth i edge_v 0) - 1 ) ((@replace_Znth Z) (((Znth i edge_u 0) - 1 )) ((2 * i )) (hd)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.seg ( &( "to_" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (tlst) (((@cons Z) ((Znth i edge_v 0)) ((@nil Z)))))) (((@cons Z) ((Znth i edge_u 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "to_" ) ) (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before )
.

Definition solver_partial_solve_wit_16 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (((@Zlength Z) (hd)) = n)) (PreH20 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH21 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH22 : (AdjBuild n m tree_edges hd nx tlst )) (PreH23 : (NxtRange m nx )) (PreH24 : (ArcToRange n m tlst )) (PreH25 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH26 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH27 : (BfsRows n tree_edges goods rows c )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 (Znth c rows inhabitant) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (AdjBuild n m tree_edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (((@Zlength Z) ((Znth c rows inhabitant))) = 100005) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= k) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (AdjBuild n m tree_edges hd nx tlst ) ”
  &&  “ (NxtRange m nx ) ”
  &&  “ (ArcToRange n m tlst ) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows c ) ”
  &&  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (0 * sizeof(INT))) 100005 (Znth c rows inhabitant) )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.undef_seg cost 1 (n + 1 ) )
  **  (IntArray.undef_full ( &( "tmp_" ) ) k )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
.

Definition solver_partial_solve_wit_17 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (c - 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (c <= k) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp)) = (c - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp (c - 1 ) ) ”
  &&  ((((( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) + (v * sizeof(INT)))) # Int  |-> ((@Znth Z) (v) ((Znth c rows inhabitant)) (0)))
  **  (IntArray.missing_i (( &( "dist_" ) ) + (c * (100005 * sizeof(INT)))) v 0 100005 (Znth c rows inhabitant) )
  **  (IntArray2.missing_i ( &( "dist_" ) ) c 0 105 100005 rows )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (c - 1 ) k )
.

Definition solver_partial_solve_wit_18 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z) (c: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (c <= k)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (1 <= c)) (PreH22 : (c <= (k + 1 ))) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (tp)) = (c - 1 ))) (PreH31 : (TmpPrefix n tree_edges goods v tp (c - 1 ) )),
  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
  **  (IntArray.undef_seg ( &( "tmp_" ) ) (c - 1 ) k )
|--
  “ (c <= k) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= (k + 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (tp)) = (c - 1 )) ”
  &&  “ (TmpPrefix n tree_edges goods v tp (c - 1 ) ) ”
  &&  (((( &( "tmp_" ) ) + ((c - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "tmp_" ) ) ((c - 1 ) + 1 ) k )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.seg ( &( "tmp_" ) ) 0 (c - 1 ) tp )
.

Definition solver_partial_solve_wit_19 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (tp: (@list Z)) (v: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (Pre k s tree_edges goods )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= s)) (PreH7 : (s <= k)) (PreH8 : (k <= 100)) (PreH9 : (k <= n)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH12 : (n = ((@Zlength Z) (goods)))) (PreH13 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH14 : (((@Zlength Z) (edge_u)) = m)) (PreH15 : (((@Zlength Z) (edge_v)) = m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant))))))) (PreH17 : (1 <= v)) (PreH18 : (v <= n)) (PreH19 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH20 : (((@Zlength Z) (hd)) = n)) (PreH21 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH22 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH23 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH24 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH25 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH26 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH27 : (TmpPrefix n tree_edges goods v tp k )),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k tp )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (0 <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i goods 0)) /\ ((Znth i goods 0) <= k))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((1 <= ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i edge_u 0) = ((@fst Z Z) ((Znth i tree_edges inhabitant)))) /\ ((Znth i edge_v 0) = ((@snd Z Z) ((Znth i tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (TmpPrefix n tree_edges goods v tp k ) ”
  &&  (IntArray.full (( &( "tmp_" ) ) + (0 * sizeof(INT))) k tp )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
.

Definition solver_partial_solve_wit_20 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (i < s) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= s) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (l1)) = k) ”
  &&  “ (mono_nondec l1 ) ”
  &&  “ (((@Zlength Z) (tp0)) = k) ”
  &&  “ (TmpPrefix n tree_edges goods v tp0 k ) ”
  &&  “ (Permutation tp0 l1 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 )))) ”
  &&  “ (sum = (ZSum (((@sublist Z) (0) (i) (l1))))) ”
  &&  (((( &( "tmp_" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i ( &( "tmp_" ) ) i 0 k l1 )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
.

Definition solver_partial_solve_wit_21 :=
forall (tree_edges: (@list (Z * Z))) (goods: (@list Z)) (edge_u: (@list Z)) (edge_v: (@list Z)) (n: Z) (m: Z) (k: Z) (s: Z) (a: Z) (eu: Z) (ev: Z) (cost: Z) (hd: (@list Z)) (nx: (@list Z)) (tlst: (@list Z)) (rows: (@list (@list Z))) (out: (@list Z)) (l1: (@list Z)) (v: Z) (i: Z) (tp0: (@list Z)) (sum: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= s)) (PreH2 : (Pre k s tree_edges goods )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (1 <= s)) (PreH8 : (s <= k)) (PreH9 : (k <= 100)) (PreH10 : (k <= n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k)))) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH13 : (n = ((@Zlength Z) (goods)))) (PreH14 : (m = ((@Zlength (Z * Z)) (tree_edges)))) (PreH15 : (((@Zlength Z) (edge_u)) = m)) (PreH16 : (((@Zlength Z) (edge_v)) = m)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))))) (PreH18 : (1 <= v)) (PreH19 : (v <= n)) (PreH20 : (((@Zlength Z) (out)) = (v - 1 ))) (PreH21 : (0 <= i)) (PreH22 : (i <= s)) (PreH23 : (((@Zlength Z) (hd)) = n)) (PreH24 : (((@Zlength Z) (nx)) = (2 * m ))) (PreH25 : (((@Zlength Z) (tlst)) = (2 * m ))) (PreH26 : (((@Zlength (@list Z)) (rows)) = 105)) (PreH27 : forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005))) (PreH28 : (BfsRows n tree_edges goods rows (k + 1 ) )) (PreH29 : (OutPrefix n s tree_edges goods out (v - 1 ) )) (PreH30 : (((@Zlength Z) (l1)) = k)) (PreH31 : (mono_nondec l1 )) (PreH32 : (((@Zlength Z) (tp0)) = k)) (PreH33 : (TmpPrefix n tree_edges goods v tp0 k )) (PreH34 : (Permutation tp0 l1 )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 ))))) (PreH36 : (sum = (ZSum (((@sublist Z) (0) (i) (l1)))))),
  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (Int64Array.undef_seg cost v (n + 1 ) )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
|--
  “ (i >= s) ”
  &&  “ (Pre k s tree_edges goods ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (k <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((1 <= (Znth i_2 goods 0)) /\ ((Znth i_2 goods 0) <= k))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((((1 <= ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (1 <= ((@snd Z Z) ((Znth i_2 tree_edges inhabitant))))) /\ (((@snd Z Z) ((Znth i_2 tree_edges inhabitant))) <= n)) /\ (((@fst Z Z) ((Znth i_2 tree_edges inhabitant))) <> ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (n = ((@Zlength Z) (goods))) ”
  &&  “ (m = ((@Zlength (Z * Z)) (tree_edges))) ”
  &&  “ (((@Zlength Z) (edge_u)) = m) ”
  &&  “ (((@Zlength Z) (edge_v)) = m) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < m)) -> (((Znth i_2 edge_u 0) = ((@fst Z Z) ((Znth i_2 tree_edges inhabitant)))) /\ ((Znth i_2 edge_v 0) = ((@snd Z Z) ((Znth i_2 tree_edges inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (((@Zlength Z) (out)) = (v - 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= s) ”
  &&  “ (((@Zlength Z) (hd)) = n) ”
  &&  “ (((@Zlength Z) (nx)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (tlst)) = (2 * m )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = 105) ”
  &&  “ forall (cc : Z), (((0 <= cc) /\ (cc < 105)) -> (((@Zlength Z) ((Znth cc rows inhabitant))) = 100005)) ”
  &&  “ (BfsRows n tree_edges goods rows (k + 1 ) ) ”
  &&  “ (OutPrefix n s tree_edges goods out (v - 1 ) ) ”
  &&  “ (((@Zlength Z) (l1)) = k) ”
  &&  “ (mono_nondec l1 ) ”
  &&  “ (((@Zlength Z) (tp0)) = k) ”
  &&  “ (TmpPrefix n tree_edges goods v tp0 k ) ”
  &&  “ (Permutation tp0 l1 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((0 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= (n - 1 )))) ”
  &&  “ (sum = (ZSum (((@sublist Z) (0) (i) (l1))))) ”
  &&  (((cost + (v * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg cost (v + 1 ) (n + 1 ) )
  **  (IntArray.seg a 1 (n + 1 ) goods )
  **  (IntArray.full eu m edge_u )
  **  (IntArray.full ev m edge_v )
  **  (Int64Array.seg cost 1 v out )
  **  (IntArray.seg ( &( "head_" ) ) 1 (n + 1 ) hd )
  **  (IntArray.full ( &( "nxt_" ) ) (2 * m ) nx )
  **  (IntArray.full ( &( "to_" ) ) (2 * m ) tlst )
  **  (IntArray.undef_full ( &( "queue_" ) ) n )
  **  (IntArray.full ( &( "tmp_" ) ) k l1 )
  **  (IntArray2.full ( &( "dist_" ) ) 105 100005 rows )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_bfs_type_safety_wit_1 : bfs_type_safety_wit_1.
Axiom proof_of_bfs_type_safety_wit_2 : bfs_type_safety_wit_2.
Axiom proof_of_bfs_type_safety_wit_3 : bfs_type_safety_wit_3.
Axiom proof_of_bfs_type_safety_wit_4 : bfs_type_safety_wit_4.
Axiom proof_of_bfs_type_safety_wit_5 : bfs_type_safety_wit_5.
Axiom proof_of_bfs_type_safety_wit_6 : bfs_type_safety_wit_6.
Axiom proof_of_bfs_type_safety_wit_7 : bfs_type_safety_wit_7.
Axiom proof_of_bfs_type_safety_wit_8 : bfs_type_safety_wit_8.
Axiom proof_of_bfs_type_safety_wit_9 : bfs_type_safety_wit_9.
Axiom proof_of_bfs_type_safety_wit_10 : bfs_type_safety_wit_10.
Axiom proof_of_bfs_type_safety_wit_11 : bfs_type_safety_wit_11.
Axiom proof_of_bfs_type_safety_wit_12 : bfs_type_safety_wit_12.
Axiom proof_of_bfs_type_safety_wit_13 : bfs_type_safety_wit_13.
Axiom proof_of_bfs_type_safety_wit_14 : bfs_type_safety_wit_14.
Axiom proof_of_bfs_type_safety_wit_15 : bfs_type_safety_wit_15.
Axiom proof_of_bfs_type_safety_wit_16 : bfs_type_safety_wit_16.
Axiom proof_of_bfs_type_safety_wit_17 : bfs_type_safety_wit_17.
Axiom proof_of_bfs_type_safety_wit_18 : bfs_type_safety_wit_18.
Axiom proof_of_bfs_type_safety_wit_19 : bfs_type_safety_wit_19.
Axiom proof_of_bfs_type_safety_wit_20 : bfs_type_safety_wit_20.
Axiom proof_of_bfs_type_safety_wit_21 : bfs_type_safety_wit_21.
Axiom proof_of_bfs_type_safety_wit_22 : bfs_type_safety_wit_22.
Axiom proof_of_bfs_type_safety_wit_23 : bfs_type_safety_wit_23.
Axiom proof_of_bfs_type_safety_wit_24 : bfs_type_safety_wit_24.
Axiom proof_of_bfs_type_entail_wit_1 : bfs_type_entail_wit_1.
Axiom proof_of_bfs_type_entail_wit_2 : bfs_type_entail_wit_2.
Axiom proof_of_bfs_type_entail_wit_3 : bfs_type_entail_wit_3.
Axiom proof_of_bfs_type_entail_wit_4_1 : bfs_type_entail_wit_4_1.
Axiom proof_of_bfs_type_entail_wit_4_2 : bfs_type_entail_wit_4_2.
Axiom proof_of_bfs_type_entail_wit_5 : bfs_type_entail_wit_5.
Axiom proof_of_bfs_type_entail_wit_6 : bfs_type_entail_wit_6.
Axiom proof_of_bfs_type_entail_wit_7 : bfs_type_entail_wit_7.
Axiom proof_of_bfs_type_entail_wit_8_1 : bfs_type_entail_wit_8_1.
Axiom proof_of_bfs_type_entail_wit_8_2 : bfs_type_entail_wit_8_2.
Axiom proof_of_bfs_type_entail_wit_9 : bfs_type_entail_wit_9.
Axiom proof_of_bfs_type_return_wit_1 : bfs_type_return_wit_1.
Axiom proof_of_bfs_type_partial_solve_wit_1 : bfs_type_partial_solve_wit_1.
Axiom proof_of_bfs_type_partial_solve_wit_2 : bfs_type_partial_solve_wit_2.
Axiom proof_of_bfs_type_partial_solve_wit_3 : bfs_type_partial_solve_wit_3.
Axiom proof_of_bfs_type_partial_solve_wit_4 : bfs_type_partial_solve_wit_4.
Axiom proof_of_bfs_type_partial_solve_wit_5 : bfs_type_partial_solve_wit_5.
Axiom proof_of_bfs_type_partial_solve_wit_6 : bfs_type_partial_solve_wit_6.
Axiom proof_of_bfs_type_partial_solve_wit_7 : bfs_type_partial_solve_wit_7.
Axiom proof_of_bfs_type_partial_solve_wit_8 : bfs_type_partial_solve_wit_8.
Axiom proof_of_bfs_type_partial_solve_wit_9 : bfs_type_partial_solve_wit_9.
Axiom proof_of_bfs_type_partial_solve_wit_10 : bfs_type_partial_solve_wit_10.
Axiom proof_of_bfs_type_partial_solve_wit_11 : bfs_type_partial_solve_wit_11.
Axiom proof_of_bfs_type_partial_solve_wit_12 : bfs_type_partial_solve_wit_12.
Axiom proof_of_bfs_type_partial_solve_wit_13 : bfs_type_partial_solve_wit_13.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14 : solver_entail_wit_14.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15.
Axiom proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16.
Axiom proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17.
Axiom proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18.
Axiom proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19.
Axiom proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20.
Axiom proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21.

End VC_Correct.
