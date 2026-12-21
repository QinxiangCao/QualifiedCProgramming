From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P051_986A_fair_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib.
Module Export ProgramPredicates := P051_986A_fair_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End solver.
Module bfs_type.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End bfs_type.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End quicksort.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module bfs_type.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "bfs_type" ) ) Specs.bfs_type.default.
End WithCEnv.
End bfs_type.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End WithCEnv.
End quicksort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
