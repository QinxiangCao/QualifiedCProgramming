From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Local Open Scope monad.
Require Import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_lib.
Require Import ListLib.Base.Positional.
From SumLib Require Import ZRange.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module kruskal.
Definition low_level_spec : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype :=
  fun F =>
ALL (orig_u: (@list Z)),
ALL (orig_v: (@list Z)),
ALL (orig_w: (@list Z)),
ALL (g: G),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) =>
  (“ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X ) ”
  &&  (IntArray.full u m orig_u )
  **  (IntArray.full v m orig_v )
  **  (IntArray.full w m orig_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) retval =>
  (EX (l_u: (@list Z))  (l_v: (@list Z))  (l_w: (@list Z))  (edge_order: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G)  (retval_ru: Z)  (retval_rv: Z)  (retval_rw: Z) ,
  “ ((@safeExec St unit) (kruskal_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype :=
  fun F =>
ALL (orig_u: (@list Z)),
ALL (orig_v: (@list Z)),
ALL (orig_w: (@list Z)),
ALL (g: G),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) =>
  (“ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  (IntArray.full u m orig_u )
  **  (IntArray.full v m orig_v )
  **  (IntArray.full w m orig_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) retval =>
  (EX (l_u: (@list Z))  (l_v: (@list Z))  (l_w: (@list Z))  (edge_order: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G)  (retval_ru: Z)  (retval_rv: Z)  (retval_rw: Z) ,
  “ (return_is_mst g rg ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )))
  F.
End kruskal.
Module quickByWeight.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (orig_u: (@list Z)),
ALL (orig_v: (@list Z)),
ALL (orig_w: (@list Z)),
ALL (edge_order: (@list Z)),
ALL (l_u: (@list Z)),
ALL (l_v: (@list Z)),
ALL (l_w: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32], void)%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), (_ as n)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), (_ as n)))) (_ : unit) =>
  (EX (l_u1: (@list Z))  (l_v1: (@list Z))  (l_w1: (@list Z))  (edge_order1: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )))
  F.
End quickByWeight.
Module quickByWeightRange.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (orig_u: (@list Z)),
ALL (orig_v: (@list Z)),
ALL (orig_w: (@list Z)),
ALL (edge_order: (@list Z)),
ALL (l_u: (@list Z)),
ALL (l_v: (@list Z)),
ALL (l_w: (@list Z)),
ALL (n: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as left), (_ as right))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as left), (_ as right))))) (_ : unit) =>
  (EX (l_u1: (@list Z))  (l_v1: (@list Z))  (l_w1: (@list Z))  (edge_order1: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ (edge_arrays_range_sorted_by_weight l_w1 left right ) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )))
  F.
End quickByWeightRange.
Module partitionByWeight.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (orig_u: (@list Z)),
ALL (orig_v: (@list Z)),
ALL (orig_w: (@list Z)),
ALL (edge_order: (@list Z)),
ALL (l_u: (@list Z)),
ALL (l_v: (@list Z)),
ALL (l_w: (@list Z)),
ALL (n: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as left), (_ as right))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as left), (_ as right))))) retval =>
  (EX (l_u1: (@list Z))  (l_v1: (@list Z))  (l_w1: (@list Z))  (edge_order1: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ (edge_arrays_partitioned_by_weight_at l_w1 left right retval ) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )))
  F.
End partitionByWeight.
Module swap_edge.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l_u: (@list Z)),
ALL (l_v: (@list Z)),
ALL (l_w: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as i), (_ as j))))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as i), (_ as j))))) (_ : unit) =>
  (“ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )))
  F.
End swap_edge.
Module swap_int.
Definition neq : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as a), (_ as b)) =>
  (((a) # Int  |-> x)
  **  ((b) # Int  |-> y)))
  (fun '((_ as a), (_ as b)) (_ : unit) =>
  (((a) # Int  |-> y)
  **  ((b) # Int  |-> x)))
  F.
End swap_int.
Module malloc_mst_tree.
Definition default : naive_C_Rules.Spec ([],  * struct "mst_tree")%ctype :=
  fun F =>
HoareFun ([],  * struct "mst_tree")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |->_)
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |->_)
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |->_)))
  F.
End malloc_mst_tree.
Module free_int_array.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32], void)%ctype
  (fun a =>
  ((IntArray.full a n l )))
  (fun a (_ : unit) =>
  (TT && emp ))
  F.
End free_int_array.
Module malloc_int_array.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (n > 0) ”
  &&  emp))
  (fun n retval =>
  ((IntArray.undef_full retval n )))
  F.
End malloc_int_array.
Module uf_free.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"], void)%ctype
  (fun uf =>
  ((UF uf n repr_of )))
  (fun uf (_ : unit) =>
  (TT && emp ))
  F.
End uf_free.
Module uf_connected.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32; i32], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"; i32; i32], i32)%ctype
  (fun '((_ as uf), ((_ as x), (_ as y))) =>
  (“ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  (UF uf n repr_of )))
  (fun '((_ as uf), ((_ as x), (_ as y))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (uf_different_class repr_of x y ) ”
  &&  (UF uf n repr_of ))
  (“ (retval <> 0) ”
  &&  “ (uf_same_class repr_of x y ) ”
  &&  (UF uf n repr_of ))))
  F.
End uf_connected.
Module uf_union.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"; i32; i32], void)%ctype
  (fun '((_ as uf), ((_ as x), (_ as y))) =>
  (“ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= y) ”
  &&  “ (y < n) ”
  &&  (UF uf n repr_of )))
  (fun '((_ as uf), ((_ as x), (_ as y))) (_ : unit) =>
  (EX (repr_of1: (Z -> Z)) ,
  “ (uf_merge n repr_of x y repr_of1 ) ”
  &&  (UF uf n repr_of1 )))
  F.
End uf_union.
Module uf_find.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (repr_of: (Z -> Z)),
HoareFun ([ * struct "union_find"; i32], i32)%ctype
  (fun '((_ as uf), (_ as x)) =>
  (“ (0 <= x) ”
  &&  “ (x < n) ”
  &&  (UF uf n repr_of )))
  (fun '((_ as uf), (_ as x)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (retval = (repr_of (x))) ”
  &&  (UF uf n repr_of )))
  F.
End uf_find.
Module uf_create.
Definition default : naive_C_Rules.Spec ([i32],  * struct "union_find")%ctype :=
  fun F =>
HoareFun ([i32],  * struct "union_find")%ctype
  (fun n =>
  (“ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  emp))
  (fun n retval =>
  (EX (repr_of: (Z -> Z)) ,
  “ (retval <> 0) ”
  &&  “ (uf_initial n repr_of ) ”
  &&  (UF retval n repr_of )))
  F.
End uf_create.
End Specs.

Module FnPtrSpec.
Module kruskal.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "kruskal" ) ) Specs.kruskal.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "kruskal" ) ) Specs.kruskal.high_level_spec.
End kruskal.
Module quickByWeight.
Definition default : Assertion :=
  func_ptr_spec ( &( "quickByWeight" ) ) Specs.quickByWeight.default.
End quickByWeight.
Module quickByWeightRange.
Definition default : Assertion :=
  func_ptr_spec ( &( "quickByWeightRange" ) ) Specs.quickByWeightRange.default.
End quickByWeightRange.
Module partitionByWeight.
Definition default : Assertion :=
  func_ptr_spec ( &( "partitionByWeight" ) ) Specs.partitionByWeight.default.
End partitionByWeight.
Module swap_edge.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_edge" ) ) Specs.swap_edge.default.
End swap_edge.
Module swap_int.
Definition neq : Assertion :=
  func_ptr_spec ( &( "swap_int" ) ) Specs.swap_int.neq.
End swap_int.
Module malloc_mst_tree.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mst_tree" ) ) Specs.malloc_mst_tree.default.
End malloc_mst_tree.
Module free_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End free_int_array.
Module malloc_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End malloc_int_array.
Module uf_free.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_free" ) ) Specs.uf_free.default.
End uf_free.
Module uf_connected.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_connected" ) ) Specs.uf_connected.default.
End uf_connected.
Module uf_union.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_union" ) ) Specs.uf_union.default.
End uf_union.
Module uf_find.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_find" ) ) Specs.uf_find.default.
End uf_find.
Module uf_create.
Definition default : Assertion :=
  func_ptr_spec ( &( "uf_create" ) ) Specs.uf_create.default.
End uf_create.
End FnPtrSpec.

(*----- Function swap_int -----*)

Definition swap_int_return_wit_1 :=
forall (x: Z) (y: Z) (a: Z) (b: Z) ,
  ((a) # Int  |-> y)
  **  ((b) # Int  |-> x)
|--
  ((a) # Int  |-> y)
  **  ((b) # Int  |-> x)
.

(*----- Function swap_edge -----*)

Definition swap_edge_entail_wit_1 :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : (i <> j)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l_u)) = n)) (PreH8 : (((@Zlength Z) (l_v)) = n)) (PreH9 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : (i <> j)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l_u)) = n)) (PreH8 : (((@Zlength Z) (l_v)) = n)) (PreH9 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
).

Definition swap_edge_entail_wit_1_split_goal_spatial :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : (i <> j)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l_u)) = n)) (PreH8 : (((@Zlength Z) (l_v)) = n)) (PreH9 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
.

Definition swap_edge_entail_wit_2 :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : (i <> j)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l_u)) = n)) (PreH8 : (((@Zlength Z) (l_v)) = n)) (PreH9 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (0 <= j) ”
  &&  “ (j < i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : (i <> j)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l_u)) = n)) (PreH8 : (((@Zlength Z) (l_v)) = n)) (PreH9 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
).

Definition swap_edge_entail_wit_2_split_goal_spatial :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : (i <> j)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l_u)) = n)) (PreH8 : (((@Zlength Z) (l_v)) = n)) (PreH9 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
.

Definition swap_edge_return_wit_1 :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg w j n ((@replace_Znth Z) ((j - j )) ((Znth i l_w 0)) (((@sublist Z) (j) (n) (l_w)))) )
  **  (IntArray.full w j ((@replace_Znth Z) (i) ((Znth j l_w 0)) (((@sublist Z) (0) (j) (l_w)))) )
  **  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
|--
  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg w j n ((@replace_Znth Z) ((j - j )) ((Znth i l_w 0)) (((@sublist Z) (j) (n) (l_w)))) )
  **  (IntArray.full w j ((@replace_Znth Z) (i) ((Znth j l_w 0)) (((@sublist Z) (0) (j) (l_w)))) )
  **  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
|--
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )
).

Definition swap_edge_return_wit_1_split_goal_spatial :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg w j n ((@replace_Znth Z) ((j - j )) ((Znth i l_w 0)) (((@sublist Z) (j) (n) (l_w)))) )
  **  (IntArray.full w j ((@replace_Znth Z) (i) ((Znth j l_w 0)) (((@sublist Z) (0) (j) (l_w)))) )
  **  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
|--
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )
.

Definition swap_edge_return_wit_2 :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg w i n ((@replace_Znth Z) ((i - i )) ((Znth j l_w 0)) (((@sublist Z) (i) (n) (l_w)))) )
  **  (IntArray.full w i ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@sublist Z) (0) (i) (l_w)))) )
  **  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
|--
  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg w i n ((@replace_Znth Z) ((i - i )) ((Znth j l_w 0)) (((@sublist Z) (i) (n) (l_w)))) )
  **  (IntArray.full w i ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@sublist Z) (0) (i) (l_w)))) )
  **  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
|--
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )
).

Definition swap_edge_return_wit_2_split_goal_spatial :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg w i n ((@replace_Znth Z) ((i - i )) ((Znth j l_w 0)) (((@sublist Z) (i) (n) (l_w)))) )
  **  (IntArray.full w i ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@sublist Z) (0) (i) (l_w)))) )
  **  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
|--
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )
.

Definition swap_edge_return_wit_3 :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (i = j)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Z) (l_u)) = n)) (PreH7 : (((@Zlength Z) (l_v)) = n)) (PreH8 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth j l_u 0)) (l_u)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth j l_v 0)) (l_v)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth j l_w 0)) (l_w)))) )
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i = j)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Z) (l_u)) = n)) (PreH7 : (((@Zlength Z) (l_v)) = n)) (PreH8 : (((@Zlength Z) (l_w)) = n)),
  TT && emp 
|--
  “ (l_u = ((@replace_Znth Z) (i) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth i l_u 0)) (l_u))))) ”
  &&  “ (l_v = ((@replace_Znth Z) (i) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth i l_v 0)) (l_v))))) ”
  &&  “ (l_w = ((@replace_Znth Z) (i) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth i l_w 0)) (l_w))))) ”
  &&  emp
).

Definition swap_edge_return_wit_3_split_goal_1 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i = j)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Z) (l_u)) = n)) (PreH7 : (((@Zlength Z) (l_v)) = n)) (PreH8 : (((@Zlength Z) (l_w)) = n)),
  (l_u = ((@replace_Znth Z) (i) ((Znth i l_u 0)) (((@replace_Znth Z) (i) ((Znth i l_u 0)) (l_u)))))
.

Definition swap_edge_return_wit_3_split_goal_2 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i = j)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Z) (l_u)) = n)) (PreH7 : (((@Zlength Z) (l_v)) = n)) (PreH8 : (((@Zlength Z) (l_w)) = n)),
  (l_v = ((@replace_Znth Z) (i) ((Znth i l_v 0)) (((@replace_Znth Z) (i) ((Znth i l_v 0)) (l_v)))))
.

Definition swap_edge_return_wit_3_split_goal_3 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i = j)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (((@Zlength Z) (l_u)) = n)) (PreH7 : (((@Zlength Z) (l_v)) = n)) (PreH8 : (((@Zlength Z) (l_w)) = n)),
  (l_w = ((@replace_Znth Z) (i) ((Znth i l_w 0)) (((@replace_Znth Z) (i) ((Znth i l_w 0)) (l_w)))))
.

Definition swap_edge_partial_solve_wit_1_pure :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth i l_u 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_u)) 0)) ”
  &&  “ ((Znth j l_u 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_u)) 0)) ”
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth j l_u 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_u)) 0)) ”
  &&  “ ((Znth i l_u 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_u)) 0)) ”
).

Definition swap_edge_partial_solve_wit_1_pure_split_goal_1 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth j l_u 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_u)) 0)) ”
.

Definition swap_edge_partial_solve_wit_1_pure_split_goal_2 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth i l_u 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_u)) 0)) ”
.

Definition swap_edge_partial_solve_wit_1_aux :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg u j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (((u + (i * sizeof(INT)))) # Int  |-> (Znth i l_u 0))
  **  (((u + (j * sizeof(INT)))) # Int  |-> (Znth j l_u 0))
  **  (IntArray.missing_i u j j n ((@sublist Z) (j) (n) (l_u)) )
  **  (IntArray.missing_i u i 0 j ((@sublist Z) (0) (j) (l_u)) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
.

Definition swap_edge_partial_solve_wit_1 := swap_edge_partial_solve_wit_1_pure -> swap_edge_partial_solve_wit_1_aux.

Definition swap_edge_partial_solve_wit_2_pure :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth i l_v 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_v)) 0)) ”
  &&  “ ((Znth j l_v 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_v)) 0)) ”
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth j l_v 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_v)) 0)) ”
  &&  “ ((Znth i l_v 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_v)) 0)) ”
).

Definition swap_edge_partial_solve_wit_2_pure_split_goal_1 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth j l_v 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_v)) 0)) ”
.

Definition swap_edge_partial_solve_wit_2_pure_split_goal_2 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth i l_v 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_v)) 0)) ”
.

Definition swap_edge_partial_solve_wit_2_aux :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  (IntArray.seg v 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg v j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (((v + (i * sizeof(INT)))) # Int  |-> (Znth i l_v 0))
  **  (((v + (j * sizeof(INT)))) # Int  |-> (Znth j l_v 0))
  **  (IntArray.missing_i v j j n ((@sublist Z) (j) (n) (l_v)) )
  **  (IntArray.missing_i v i 0 j ((@sublist Z) (0) (j) (l_v)) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
.

Definition swap_edge_partial_solve_wit_2 := swap_edge_partial_solve_wit_2_pure -> swap_edge_partial_solve_wit_2_aux.

Definition swap_edge_partial_solve_wit_3_pure :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth i l_w 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_w)) 0)) ”
  &&  “ ((Znth j l_w 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_w)) 0)) ”
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth j l_w 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_w)) 0)) ”
  &&  “ ((Znth i l_w 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_w)) 0)) ”
).

Definition swap_edge_partial_solve_wit_3_pure_split_goal_1 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth j l_w 0) = (Znth (j - j ) ((@sublist Z) (j) (n) (l_w)) 0)) ”
.

Definition swap_edge_partial_solve_wit_3_pure_split_goal_2 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < j)) (PreH7 : (j < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ ((Znth i l_w 0) = (Znth (i - 0 ) ((@sublist Z) (0) (j) (l_w)) 0)) ”
.

Definition swap_edge_partial_solve_wit_3_aux :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < j)) (PreH3 : (j < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
  **  (IntArray.seg w 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg w j n ((@sublist Z) (j) (n) (l_w)) )
|--
  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (((w + (i * sizeof(INT)))) # Int  |-> (Znth i l_w 0))
  **  (((w + (j * sizeof(INT)))) # Int  |-> (Znth j l_w 0))
  **  (IntArray.missing_i w j j n ((@sublist Z) (j) (n) (l_w)) )
  **  (IntArray.missing_i w i 0 j ((@sublist Z) (0) (j) (l_w)) )
  **  (IntArray.seg v j n ((@replace_Znth Z) ((j - j )) ((Znth i l_v 0)) (((@sublist Z) (j) (n) (l_v)))) )
  **  (IntArray.full v j ((@replace_Znth Z) (i) ((Znth j l_v 0)) (((@sublist Z) (0) (j) (l_v)))) )
  **  (IntArray.seg u j n ((@replace_Znth Z) ((j - j )) ((Znth i l_u 0)) (((@sublist Z) (j) (n) (l_u)))) )
  **  (IntArray.full u j ((@replace_Znth Z) (i) ((Znth j l_u 0)) (((@sublist Z) (0) (j) (l_u)))) )
.

Definition swap_edge_partial_solve_wit_3 := swap_edge_partial_solve_wit_3_pure -> swap_edge_partial_solve_wit_3_aux.

Definition swap_edge_partial_solve_wit_4_pure :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth j l_u 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_u)) 0)) ”
  &&  “ ((Znth i l_u 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_u)) 0)) ”
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth i l_u 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_u)) 0)) ”
  &&  “ ((Znth j l_u 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_u)) 0)) ”
).

Definition swap_edge_partial_solve_wit_4_pure_split_goal_1 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth i l_u 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_u)) 0)) ”
.

Definition swap_edge_partial_solve_wit_4_pure_split_goal_2 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth j l_u 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_u)) 0)) ”
.

Definition swap_edge_partial_solve_wit_4_aux :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg u i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ (0 <= j) ”
  &&  “ (j < i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (((u + (i * sizeof(INT)))) # Int  |-> (Znth i l_u 0))
  **  (((u + (j * sizeof(INT)))) # Int  |-> (Znth j l_u 0))
  **  (IntArray.missing_i u i i n ((@sublist Z) (i) (n) (l_u)) )
  **  (IntArray.missing_i u j 0 i ((@sublist Z) (0) (i) (l_u)) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
.

Definition swap_edge_partial_solve_wit_4 := swap_edge_partial_solve_wit_4_pure -> swap_edge_partial_solve_wit_4_aux.

Definition swap_edge_partial_solve_wit_5_pure :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth j l_v 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_v)) 0)) ”
  &&  “ ((Znth i l_v 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_v)) 0)) ”
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth i l_v 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_v)) 0)) ”
  &&  “ ((Znth j l_v 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_v)) 0)) ”
).

Definition swap_edge_partial_solve_wit_5_pure_split_goal_1 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth i l_v 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_v)) 0)) ”
.

Definition swap_edge_partial_solve_wit_5_pure_split_goal_2 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth j l_v 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_v)) 0)) ”
.

Definition swap_edge_partial_solve_wit_5_aux :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  (IntArray.seg v 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg v i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ (0 <= j) ”
  &&  “ (j < i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (((v + (i * sizeof(INT)))) # Int  |-> (Znth i l_v 0))
  **  (((v + (j * sizeof(INT)))) # Int  |-> (Znth j l_v 0))
  **  (IntArray.missing_i v i i n ((@sublist Z) (i) (n) (l_v)) )
  **  (IntArray.missing_i v j 0 i ((@sublist Z) (0) (i) (l_v)) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
.

Definition swap_edge_partial_solve_wit_5 := swap_edge_partial_solve_wit_5_pure -> swap_edge_partial_solve_wit_5_aux.

Definition swap_edge_partial_solve_wit_6_pure :=
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth j l_w 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_w)) 0)) ”
  &&  “ ((Znth i l_w 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_w)) 0)) ”
) \/
(
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth i l_w 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_w)) 0)) ”
  &&  “ ((Znth j l_w 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_w)) 0)) ”
).

Definition swap_edge_partial_solve_wit_6_pure_split_goal_1 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth i l_w 0) = (Znth (i - i ) ((@sublist Z) (i) (n) (l_w)) 0)) ”
.

Definition swap_edge_partial_solve_wit_6_pure_split_goal_2 :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= j)) (PreH6 : (j < i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l_u)) = n)) (PreH9 : (((@Zlength Z) (l_v)) = n)) (PreH10 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ ((Znth j l_w 0) = (Znth (j - 0 ) ((@sublist Z) (0) (i) (l_w)) 0)) ”
.

Definition swap_edge_partial_solve_wit_6_aux :=
forall (n: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (i: Z) (j: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < i)) (PreH3 : (i < n)) (PreH4 : (((@Zlength Z) (l_u)) = n)) (PreH5 : (((@Zlength Z) (l_v)) = n)) (PreH6 : (((@Zlength Z) (l_w)) = n)),
  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
  **  (IntArray.seg w 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg w i n ((@sublist Z) (i) (n) (l_w)) )
|--
  “ (0 <= j) ”
  &&  “ (j < i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l_u)) = n) ”
  &&  “ (((@Zlength Z) (l_v)) = n) ”
  &&  “ (((@Zlength Z) (l_w)) = n) ”
  &&  (((w + (i * sizeof(INT)))) # Int  |-> (Znth i l_w 0))
  **  (((w + (j * sizeof(INT)))) # Int  |-> (Znth j l_w 0))
  **  (IntArray.missing_i w i i n ((@sublist Z) (i) (n) (l_w)) )
  **  (IntArray.missing_i w j 0 i ((@sublist Z) (0) (i) (l_w)) )
  **  (IntArray.seg v i n ((@replace_Znth Z) ((i - i )) ((Znth j l_v 0)) (((@sublist Z) (i) (n) (l_v)))) )
  **  (IntArray.full v i ((@replace_Znth Z) (j) ((Znth i l_v 0)) (((@sublist Z) (0) (i) (l_v)))) )
  **  (IntArray.seg u i n ((@replace_Znth Z) ((i - i )) ((Znth j l_u 0)) (((@sublist Z) (i) (n) (l_u)))) )
  **  (IntArray.full u i ((@replace_Znth Z) (j) ((Znth i l_u 0)) (((@sublist Z) (0) (i) (l_u)))) )
.

Definition swap_edge_partial_solve_wit_6 := swap_edge_partial_solve_wit_6_pure -> swap_edge_partial_solve_wit_6_aux.

(*----- Function partitionByWeight -----*)

Definition partitionByWeight_safety_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_u1)) = n)) (PreH2 : (((@Zlength Z) (l_v1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 0) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w 0))) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH16 : (Permutation edge_order edge_order1 )) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH18 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH19 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH20 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partitionByWeight_safety_wit_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_u1)) = n)) (PreH2 : (((@Zlength Z) (l_v1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 0) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w 0))) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH16 : (Permutation edge_order edge_order1 )) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH18 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH19 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH20 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partitionByWeight_safety_wit_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_u1)) = n)) (PreH2 : (((@Zlength Z) (l_v1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 0) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w 0))) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH16 : (Permutation edge_order edge_order1 )) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH18 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH19 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH20 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partitionByWeight_safety_wit_4 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_u1)) = n)) (PreH2 : (((@Zlength Z) (l_v1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 0) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w 0))) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH16 : (Permutation edge_order edge_order1 )) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH18 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH19 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH20 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partitionByWeight_safety_wit_5 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l_w1 0) >= pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH13 : (Permutation edge_order edge_order1 )) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH15 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH17 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partitionByWeight_safety_wit_6 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l_w1 0) >= pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH13 : (Permutation edge_order edge_order1 )) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH15 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH17 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partitionByWeight_entail_wit_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= left)) (PreH4 : (left <= right)) (PreH5 : (right < n)) (PreH6 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  ((( &( "j" ) )) # Int  |-> left)
  **  ((( &( "i" ) )) # Int  |-> left)
  **  (IntArray.full w n l_w )
  **  ((( &( "pivot_w" ) )) # Int  |-> (Znth right l_w 0))
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
|--
  EX (l_u1: (@list Z))  (l_v1: (@list Z))  (l_w1: (@list Z))  (edge_order1: (@list Z))  (pivot_w: Z)  (i: Z)  (j: Z) ,
  “ (pivot_w = (Znth right l_w 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w)) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0))) ”
  &&  “ ((Znth right l_w1 0) = pivot_w) ”
  &&  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (((@Zlength Z) (l_v)) = n)) (PreH2 : (((@Zlength Z) (l_u)) = n)) (PreH3 : (((@Zlength Z) (l_w)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  TT && emp 
|--
  EX (edge_order1: (@list Z)) ,
  “ (left <= left) ”
  &&  “ (left <= left) ”
  &&  “ (edge_arrays_ordered_by ((@Zlength Z) (l_v)) orig_u orig_v orig_w l_u l_v l_w edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u l_v l_w edge_order1 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < left)) -> ((Znth k l_w 0) < (Znth right l_w 0))) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < left)) -> ((Znth right l_w 0) <= (Znth k l_w 0))) ”
  &&  emp
).

Definition partitionByWeight_entail_wit_2_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_u1)) = n)) (PreH2 : (((@Zlength Z) (l_v1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 0) < pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w 0))) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH16 : (Permutation edge_order edge_order1 )) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH18 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH19 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH20 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n ((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (l_u1_2: (@list Z))  (l_v1_2: (@list Z))  (l_w1_2: (@list Z))  (edge_order1_2: (@list Z))  (pivot_w_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_w_2 = (Znth right l_w 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left <= i_2) ”
  &&  “ (i_2 <= j_2) ”
  &&  “ (j_2 <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < i_2)) -> ((Znth k l_w1_2 0) < pivot_w_2)) ”
  &&  “ forall (k : Z), (((i_2 <= k) /\ (k < j_2)) -> (pivot_w_2 <= (Znth k l_w1_2 0))) ”
  &&  “ ((Znth right l_w1_2 0) = pivot_w_2) ”
  &&  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))))) = n)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))))) = n)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))))) = n)) (PreH4 : (((@Zlength Z) (l_u1)) = n)) (PreH5 : (((@Zlength Z) (l_v1)) = n)) (PreH6 : (((@Zlength Z) (l_w1)) = n)) (PreH7 : ((Znth j l_w1 0) < pivot_w)) (PreH8 : (j < right)) (PreH9 : (pivot_w = (Znth right l_w 0))) (PreH10 : (0 <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : (0 <= left)) (PreH13 : (left <= right)) (PreH14 : (right < n)) (PreH15 : (left <= i)) (PreH16 : (i <= j)) (PreH17 : (j <= right)) (PreH18 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH19 : (Permutation edge_order edge_order1 )) (PreH20 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH21 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH22 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH23 : ((Znth right l_w1 0) = pivot_w)),
  TT && emp 
|--
  EX (edge_order1_2: (@list Z)) ,
  “ (left <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= right) ”
  &&  “ (edge_arrays_ordered_by ((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))))) orig_u orig_v orig_w ((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))) ((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))) ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order ((@replace_Znth Z) (j) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth j l_u1 0)) (l_u1)))) ((@replace_Znth Z) (j) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth j l_v1 0)) (l_v1)))) ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) edge_order1_2 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) 0) < (Znth right l_w 0))) ”
  &&  “ forall (k : Z), ((((i + 1 ) <= k) /\ (k < (j + 1 ))) -> ((Znth right l_w 0) <= (Znth k ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) 0))) ”
  &&  “ ((Znth right ((@replace_Znth Z) (j) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth j l_w1 0)) (l_w1)))) 0) = (Znth right l_w 0)) ”
  &&  emp
).

Definition partitionByWeight_entail_wit_2_2 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l_w1 0) >= pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH13 : (Permutation edge_order edge_order1 )) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH15 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH17 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  EX (l_u1_2: (@list Z))  (l_v1_2: (@list Z))  (l_w1_2: (@list Z))  (edge_order1_2: (@list Z))  (pivot_w_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_w_2 = (Znth right l_w 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left <= i_2) ”
  &&  “ (i_2 <= j_2) ”
  &&  “ (j_2 <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < i_2)) -> ((Znth k l_w1_2 0) < pivot_w_2)) ”
  &&  “ forall (k : Z), (((i_2 <= k) /\ (k < j_2)) -> (pivot_w_2 <= (Znth k l_w1_2 0))) ”
  &&  “ ((Znth right l_w1_2 0) = pivot_w_2) ”
  &&  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_v1)) = n)) (PreH2 : (((@Zlength Z) (l_u1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : ((Znth j l_w1 0) >= pivot_w)) (PreH5 : (j < right)) (PreH6 : (pivot_w = (Znth right l_w 0))) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) (PreH12 : (left <= i)) (PreH13 : (i <= j)) (PreH14 : (j <= right)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH16 : (Permutation edge_order edge_order1 )) (PreH17 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH18 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH19 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH20 : ((Znth right l_w1 0) = pivot_w)),
  TT && emp 
|--
  EX (edge_order1_2: (@list Z)) ,
  “ (i <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= right) ”
  &&  “ (edge_arrays_ordered_by ((@Zlength Z) (l_v1)) orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1_2 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < (Znth right l_w 0))) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < (j + 1 ))) -> ((Znth right l_w 0) <= (Znth k l_w1 0))) ”
  &&  “ ((Znth right l_w1 0) = (Znth right l_w 0)) ”
  &&  emp
).

Definition partitionByWeight_return_wit_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_u1)) = n)) (PreH2 : (((@Zlength Z) (l_v1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : (j >= right)) (PreH5 : (pivot_w = (Znth right l_w 0))) (PreH6 : (0 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (0 <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)) (PreH11 : (left <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= right)) (PreH14 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH15 : (Permutation edge_order edge_order1 )) (PreH16 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH17 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH18 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH19 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n ((@replace_Znth Z) (right) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth right l_u1 0)) (l_u1)))) )
  **  (IntArray.full v n ((@replace_Znth Z) (right) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth right l_v1 0)) (l_v1)))) )
  **  (IntArray.full w n ((@replace_Znth Z) (right) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth right l_w1 0)) (l_w1)))) )
|--
  EX (l_u1_2: (@list Z))  (l_v1_2: (@list Z))  (l_w1_2: (@list Z))  (edge_order1_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (left <= i) ”
  &&  “ (i <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right ) ”
  &&  “ (edge_arrays_partitioned_by_weight_at l_w1_2 left right i ) ”
  &&  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l_u1)) = n)) (PreH2 : (((@Zlength Z) (l_v1)) = n)) (PreH3 : (((@Zlength Z) (l_w1)) = n)) (PreH4 : (j >= right)) (PreH5 : (pivot_w = (Znth right l_w 0))) (PreH6 : (0 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (0 <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)) (PreH11 : (left <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= right)) (PreH14 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH15 : (Permutation edge_order edge_order1 )) (PreH16 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH17 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH18 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH19 : ((Znth right l_w1 0) = pivot_w)),
  TT && emp 
|--
  EX (edge_order1_2: (@list Z)) ,
  “ (i <= right) ”
  &&  “ (edge_arrays_ordered_by ((@Zlength Z) (l_u1)) orig_u orig_v orig_w ((@replace_Znth Z) (right) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth right l_u1 0)) (l_u1)))) ((@replace_Znth Z) (right) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth right l_v1 0)) (l_v1)))) ((@replace_Znth Z) (right) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth right l_w1 0)) (l_w1)))) edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order ((@replace_Znth Z) (right) ((Znth i l_u1 0)) (((@replace_Znth Z) (i) ((Znth right l_u1 0)) (l_u1)))) ((@replace_Znth Z) (right) ((Znth i l_v1 0)) (((@replace_Znth Z) (i) ((Znth right l_v1 0)) (l_v1)))) ((@replace_Znth Z) (right) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth right l_w1 0)) (l_w1)))) edge_order1_2 left right ) ”
  &&  “ (edge_arrays_partitioned_by_weight_at ((@replace_Znth Z) (right) ((Znth i l_w1 0)) (((@replace_Znth Z) (i) ((Znth right l_w1 0)) (l_w1)))) left right i ) ”
  &&  emp
).

Definition partitionByWeight_partial_solve_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= left)) (PreH4 : (left <= right)) (PreH5 : (right < n)) (PreH6 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (((w + (right * sizeof(INT)))) # Int  |-> (Znth right l_w 0))
  **  (IntArray.missing_i w right 0 n l_w )
  **  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
.

Definition partitionByWeight_partial_solve_wit_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (j < right)) (PreH2 : (pivot_w = (Znth right l_w 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < n)) (PreH8 : (left <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH12 : (Permutation edge_order edge_order1 )) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH14 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH16 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (j < right) ”
  &&  “ (pivot_w = (Znth right l_w 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w)) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0))) ”
  &&  “ ((Znth right l_w1 0) = pivot_w) ”
  &&  (((w + (j * sizeof(INT)))) # Int  |-> (Znth j l_w1 0))
  **  (IntArray.missing_i w j 0 n l_w1 )
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
.

Definition partitionByWeight_partial_solve_wit_3_pure :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l_w1 0) < pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH13 : (Permutation edge_order edge_order1 )) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH15 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH17 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ (((@Zlength Z) (l_w1)) = n) ”
  &&  “ (((@Zlength Z) (l_v1)) = n) ”
  &&  “ (((@Zlength Z) (l_u1)) = n) ”
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 0) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w 0))) (PreH14 : (0 <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH23 : (Permutation edge_order edge_order1 )) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH25 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH26 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH27 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ (((@Zlength Z) (l_u1)) = n) ”
  &&  “ (((@Zlength Z) (l_v1)) = n) ”
  &&  “ (((@Zlength Z) (l_w1)) = n) ”
).

Definition partitionByWeight_partial_solve_wit_3_pure_split_goal_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 0) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w 0))) (PreH14 : (0 <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH23 : (Permutation edge_order edge_order1 )) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH25 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH26 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH27 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ (((@Zlength Z) (l_u1)) = n) ”
.

Definition partitionByWeight_partial_solve_wit_3_pure_split_goal_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 0) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w 0))) (PreH14 : (0 <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH23 : (Permutation edge_order edge_order1 )) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH25 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH26 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH27 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ (((@Zlength Z) (l_v1)) = n) ”
.

Definition partitionByWeight_partial_solve_wit_3_pure_split_goal_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (pivot_w <= INT_MAX)) (PreH4 : (right <= INT_MAX)) (PreH5 : (left <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (pivot_w >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : ((Znth j l_w1 0) < pivot_w)) (PreH12 : (j < right)) (PreH13 : (pivot_w = (Znth right l_w 0))) (PreH14 : (0 <= n)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) (PreH19 : (left <= i)) (PreH20 : (i <= j)) (PreH21 : (j <= right)) (PreH22 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH23 : (Permutation edge_order edge_order1 )) (PreH24 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH25 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH26 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH27 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ (((@Zlength Z) (l_w1)) = n) ”
.

Definition partitionByWeight_partial_solve_wit_3_aux :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l_w1 0) < pivot_w)) (PreH2 : (j < right)) (PreH3 : (pivot_w = (Znth right l_w 0))) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (0 <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (left <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= right)) (PreH12 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH13 : (Permutation edge_order edge_order1 )) (PreH14 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH15 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH16 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH17 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full w n l_w1 )
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l_u1)) = n) ”
  &&  “ (((@Zlength Z) (l_v1)) = n) ”
  &&  “ (((@Zlength Z) (l_w1)) = n) ”
  &&  “ ((Znth j l_w1 0) < pivot_w) ”
  &&  “ (j < right) ”
  &&  “ (pivot_w = (Znth right l_w 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w)) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0))) ”
  &&  “ ((Znth right l_w1 0) = pivot_w) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
.

Definition partitionByWeight_partial_solve_wit_3 := partitionByWeight_partial_solve_wit_3_pure -> partitionByWeight_partial_solve_wit_3_aux.

Definition partitionByWeight_partial_solve_wit_4_pure :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (j >= right)) (PreH2 : (pivot_w = (Znth right l_w 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < n)) (PreH8 : (left <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH12 : (Permutation edge_order edge_order1 )) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH14 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH16 : ((Znth right l_w1 0) = pivot_w)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (((@Zlength Z) (l_w1)) = n) ”
  &&  “ (((@Zlength Z) (l_v1)) = n) ”
  &&  “ (((@Zlength Z) (l_u1)) = n) ”
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w 0))) (PreH11 : (0 <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH20 : (Permutation edge_order edge_order1 )) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH22 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH23 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH24 : ((Znth right l_w1 0) = pivot_w)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (((@Zlength Z) (l_u1)) = n) ”
  &&  “ (((@Zlength Z) (l_v1)) = n) ”
  &&  “ (((@Zlength Z) (l_w1)) = n) ”
).

Definition partitionByWeight_partial_solve_wit_4_pure_split_goal_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w 0))) (PreH11 : (0 <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH20 : (Permutation edge_order edge_order1 )) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH22 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH23 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH24 : ((Znth right l_w1 0) = pivot_w)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (((@Zlength Z) (l_u1)) = n) ”
.

Definition partitionByWeight_partial_solve_wit_4_pure_split_goal_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w 0))) (PreH11 : (0 <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH20 : (Permutation edge_order edge_order1 )) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH22 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH23 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH24 : ((Znth right l_w1 0) = pivot_w)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (((@Zlength Z) (l_v1)) = n) ”
.

Definition partitionByWeight_partial_solve_wit_4_pure_split_goal_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (pivot_w <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (pivot_w >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (j >= right)) (PreH10 : (pivot_w = (Znth right l_w 0))) (PreH11 : (0 <= n)) (PreH12 : (n <= INT_MAX)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) (PreH16 : (left <= i)) (PreH17 : (i <= j)) (PreH18 : (j <= right)) (PreH19 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH20 : (Permutation edge_order edge_order1 )) (PreH21 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH22 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH23 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH24 : ((Znth right l_w1 0) = pivot_w)),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot_w" ) )) # Int  |-> pivot_w)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (((@Zlength Z) (l_w1)) = n) ”
.

Definition partitionByWeight_partial_solve_wit_4_aux :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (pivot_w: Z) (i: Z) (j: Z)  (PreH1 : (j >= right)) (PreH2 : (pivot_w = (Znth right l_w 0))) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= left)) (PreH6 : (left <= right)) (PreH7 : (right < n)) (PreH8 : (left <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH12 : (Permutation edge_order edge_order1 )) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH14 : forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w))) (PreH15 : forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0)))) (PreH16 : ((Znth right l_w1 0) = pivot_w)),
  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l_u1)) = n) ”
  &&  “ (((@Zlength Z) (l_v1)) = n) ”
  &&  “ (((@Zlength Z) (l_w1)) = n) ”
  &&  “ (j >= right) ”
  &&  “ (pivot_w = (Znth right l_w 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ forall (k : Z), (((left <= k) /\ (k < i)) -> ((Znth k l_w1 0) < pivot_w)) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < j)) -> (pivot_w <= (Znth k l_w1 0))) ”
  &&  “ ((Znth right l_w1 0) = pivot_w) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
.

Definition partitionByWeight_partial_solve_wit_4 := partitionByWeight_partial_solve_wit_4_pure -> partitionByWeight_partial_solve_wit_4_aux.

(*----- Function quickByWeightRange -----*)

Definition quickByWeightRange_safety_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation edge_order edge_order1 )) (PreH7 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH8 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH9 : (left < right)) (PreH10 : (0 <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quickByWeightRange_safety_wit_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation edge_order edge_order1 )) (PreH7 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH8 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH9 : (left < right)) (PreH10 : (0 <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quickByWeightRange_safety_wit_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (l_u1_2: (@list Z)) (l_v1_2: (@list Z)) (l_w1_2: (@list Z)) (edge_order1_2: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 )) (PreH4 : (Permutation edge_order1 edge_order1_2 )) (PreH5 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1 ) )) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1 ) )) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH12 : (Permutation edge_order edge_order1 )) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH14 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= INT_MAX)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quickByWeightRange_safety_wit_4 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (l_u1_2: (@list Z)) (l_v1_2: (@list Z)) (l_w1_2: (@list Z)) (edge_order1_2: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 )) (PreH4 : (Permutation edge_order1 edge_order1_2 )) (PreH5 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1 ) )) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1 ) )) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH12 : (Permutation edge_order edge_order1 )) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH14 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= INT_MAX)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quickByWeightRange_return_wit_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (l_u1_2: (@list Z)) (l_v1_2: (@list Z)) (l_w1_2: (@list Z)) (edge_order1_2: (@list Z)) (l_u1_3: (@list Z)) (l_v1_3: (@list Z)) (l_w1_3: (@list Z)) (edge_order1_3: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_3 l_v1_3 l_w1_3 edge_order1_3 )) (PreH4 : (Permutation edge_order1_2 edge_order1_3 )) (PreH5 : (same_outside_edge_arrays_range l_u1_2 l_v1_2 l_w1_2 edge_order1_2 l_u1_3 l_v1_3 l_w1_3 edge_order1_3 (retval + 1 ) right )) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_3 (retval + 1 ) right )) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 )) (PreH10 : (Permutation edge_order1 edge_order1_2 )) (PreH11 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1 ) )) (PreH12 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1 ) )) (PreH13 : (0 <= n)) (PreH14 : (n <= INT_MAX)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH18 : (Permutation edge_order edge_order1 )) (PreH19 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH20 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH21 : (left < right)) (PreH22 : (0 <= n)) (PreH23 : (n <= INT_MAX)) (PreH24 : (0 <= left)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1_3 )
  **  (IntArray.full v n l_v1_3 )
  **  (IntArray.full w n l_w1_3 )
|--
  EX (l_u1_4: (@list Z))  (l_v1_4: (@list Z))  (l_w1_4: (@list Z))  (edge_order1_4: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_4 l_v1_4 l_w1_4 edge_order1_4 ) ”
  &&  “ (Permutation edge_order edge_order1_4 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_4 l_v1_4 l_w1_4 edge_order1_4 left right ) ”
  &&  “ (edge_arrays_range_sorted_by_weight l_w1_4 left right ) ”
  &&  (IntArray.full u n l_u1_4 )
  **  (IntArray.full v n l_v1_4 )
  **  (IntArray.full w n l_w1_4 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (l_u1_2: (@list Z)) (l_v1_2: (@list Z)) (l_w1_2: (@list Z)) (edge_order1_2: (@list Z)) (l_u1_3: (@list Z)) (l_v1_3: (@list Z)) (l_w1_3: (@list Z)) (edge_order1_3: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_3 l_v1_3 l_w1_3 edge_order1_3 )) (PreH4 : (Permutation edge_order1_2 edge_order1_3 )) (PreH5 : (same_outside_edge_arrays_range l_u1_2 l_v1_2 l_w1_2 edge_order1_2 l_u1_3 l_v1_3 l_w1_3 edge_order1_3 (retval + 1 ) right )) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_3 (retval + 1 ) right )) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 )) (PreH10 : (Permutation edge_order1 edge_order1_2 )) (PreH11 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1 ) )) (PreH12 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1 ) )) (PreH13 : (0 <= n)) (PreH14 : (n <= INT_MAX)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH18 : (Permutation edge_order edge_order1 )) (PreH19 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH20 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH21 : (left < right)) (PreH22 : (0 <= n)) (PreH23 : (n <= INT_MAX)) (PreH24 : (0 <= left)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  TT && emp 
|--
  EX (edge_order1_4: (@list Z)) ,
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_3 l_v1_3 l_w1_3 edge_order1_4 ) ”
  &&  “ (Permutation edge_order edge_order1_4 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_3 l_v1_3 l_w1_3 edge_order1_4 left right ) ”
  &&  “ (edge_arrays_range_sorted_by_weight l_w1_3 left right ) ”
  &&  emp
).

Definition quickByWeightRange_return_wit_2 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  EX (l_u1: (@list Z))  (l_v1: (@list Z))  (l_w1: (@list Z))  (edge_order1: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ (edge_arrays_range_sorted_by_weight l_w1 left right ) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  TT && emp 
|--
  EX (edge_order1: (@list Z)) ,
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u l_v l_w edge_order1 left right ) ”
  &&  “ (edge_arrays_range_sorted_by_weight l_w left right ) ”
  &&  emp
).

Definition quickByWeightRange_partial_solve_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
.

Definition quickByWeightRange_partial_solve_wit_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation edge_order edge_order1 )) (PreH7 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH8 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH9 : (left < right)) (PreH10 : (0 <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < n)) (PreH15 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ (edge_arrays_partitioned_by_weight_at l_w1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
.

Definition quickByWeightRange_partial_solve_wit_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (u: Z) (v: Z) (w: Z) (left: Z) (right: Z) (retval: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (l_u1_2: (@list Z)) (l_v1_2: (@list Z)) (l_w1_2: (@list Z)) (edge_order1_2: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 )) (PreH4 : (Permutation edge_order1 edge_order1_2 )) (PreH5 : (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1 ) )) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1 ) )) (PreH7 : (0 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH12 : (Permutation edge_order edge_order1 )) (PreH13 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right )) (PreH14 : (edge_arrays_partitioned_by_weight_at l_w1 left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (n <= INT_MAX)) (PreH18 : (0 <= left)) (PreH19 : ((-1) <= right)) (PreH20 : (right < n)) (PreH21 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 ) ”
  &&  “ (Permutation edge_order1 edge_order1_2 ) ”
  &&  “ (same_outside_edge_arrays_range l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left (retval - 1 ) ) ”
  &&  “ (edge_arrays_range_sorted_by_weight l_w1_2 left (retval - 1 ) ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right ) ”
  &&  “ (edge_arrays_partitioned_by_weight_at l_w1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
.

(*----- Function quickByWeight -----*)

Definition quickByWeight_safety_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quickByWeight_safety_wit_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition quickByWeight_safety_wit_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quickByWeight_safety_wit_4 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quickByWeight_return_wit_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (n: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH4 : (Permutation edge_order edge_order1 )) (PreH5 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 0 (n - 1 ) )) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1 0 (n - 1 ) )) (PreH7 : (n > 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
|--
  EX (l_u1_2: (@list Z))  (l_v1_2: (@list Z))  (l_w1_2: (@list Z))  (edge_order1_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  (IntArray.full u n l_u1_2 )
  **  (IntArray.full v n l_v1_2 )
  **  (IntArray.full w n l_w1_2 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH4 : (Permutation edge_order edge_order1 )) (PreH5 : (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 0 (n - 1 ) )) (PreH6 : (edge_arrays_range_sorted_by_weight l_w1 0 (n - 1 ) )) (PreH7 : (n > 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  TT && emp 
|--
  EX (edge_order1_2: (@list Z)) ,
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1_2 ) ”
  &&  “ (Permutation edge_order edge_order1_2 ) ”
  &&  emp
).

Definition quickByWeight_return_wit_2 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (n: Z)  (PreH1 : (n <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  EX (l_u1: (@list Z))  (l_v1: (@list Z))  (l_w1: (@list Z))  (edge_order1: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  (IntArray.full u n l_u1 )
  **  (IntArray.full v n l_v1 )
  **  (IntArray.full w n l_w1 )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (n: Z)  (PreH1 : (n <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  TT && emp 
|--
  EX (edge_order1: (@list Z)) ,
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u l_v l_w edge_order1 ) ”
  &&  “ (Permutation edge_order edge_order1 ) ”
  &&  emp
).

Definition quickByWeight_partial_solve_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (edge_order: (@list Z)) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (u: Z) (v: Z) (w: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order )),
  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  (IntArray.full u n l_u )
  **  (IntArray.full v n l_v )
  **  (IntArray.full w n l_w )
.

(*----- Function kruskal -----*)

Definition kruskal_safety_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z))  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "out_u" ) )) # Ptr  |->_)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition kruskal_safety_wit_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z))  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "out_u" ) )) # Ptr  |->_)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kruskal_safety_wit_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "out_v" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval_2)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition kruskal_safety_wit_4 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "out_v" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval_2)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kruskal_safety_wit_5 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "out_w" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval_2)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition kruskal_safety_wit_6 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "out_w" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval_2)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kruskal_safety_wit_7 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "chosen" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_4 (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval_2)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kruskal_safety_wit_8 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "chosen" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_4 (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval_2)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kruskal_safety_wit_9 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g )) (PreH11 : (KruskalEnv g )) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH13 : (kruskal_scan_state g edge_order i chosen s )) (PreH14 : (kruskal_scan_phase g s chosen )) (PreH15 : (union_find_connectivity_matches_state g s repr_of )) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH17 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition kruskal_safety_wit_10 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (i < m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g )) (PreH11 : (KruskalEnv g )) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH13 : (kruskal_scan_state g edge_order i chosen s )) (PreH14 : (kruskal_scan_phase g s chosen )) (PreH15 : (union_find_connectivity_matches_state g s repr_of )) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH17 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kruskal_safety_wit_11 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (root_u <> root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.seg out_w 0 (chosen + 1 ) ((@app Z) (l_out_w) (((@cons Z) (edge_w) ((@nil Z))))) )
  **  (IntArray.undef_seg out_w (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (chosen + 1 ) ((@app Z) (l_out_v) (((@cons Z) (edge_v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "edge_u" ) )) # Int  |-> edge_u)
  **  ((( &( "edge_v" ) )) # Int  |-> edge_v)
  **  ((( &( "edge_w" ) )) # Int  |-> edge_w)
  **  ((( &( "root_u" ) )) # Int  |-> root_u)
  **  ((( &( "root_v" ) )) # Int  |-> root_v)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
|--
  “ ((chosen + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (chosen + 1 )) ”
.

Definition kruskal_safety_wit_12 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (root_u <> root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.seg out_w 0 (chosen + 1 ) ((@app Z) (l_out_w) (((@cons Z) (edge_w) ((@nil Z))))) )
  **  (IntArray.undef_seg out_w (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (chosen + 1 ) ((@app Z) (l_out_v) (((@cons Z) (edge_v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "edge_u" ) )) # Int  |-> edge_u)
  **  ((( &( "edge_v" ) )) # Int  |-> edge_v)
  **  ((( &( "edge_w" ) )) # Int  |-> edge_w)
  **  ((( &( "root_u" ) )) # Int  |-> root_u)
  **  ((( &( "root_v" ) )) # Int  |-> root_v)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kruskal_safety_wit_13 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s_after: St) (repr_of_after: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < m)) (PreH3 : (0 <= chosen)) (PreH4 : (chosen <= (n - 1 ))) (PreH5 : (edge_u = (Znth i l_u 0))) (PreH6 : (edge_v = (Znth i l_v 0))) (PreH7 : (edge_w = (Znth i l_w 0))) (PreH8 : (0 <= edge_u)) (PreH9 : (edge_u < n)) (PreH10 : (0 <= edge_v)) (PreH11 : (edge_v < n)) (PreH12 : (0 <= root_u)) (PreH13 : (root_u < n)) (PreH14 : (0 <= root_v)) (PreH15 : (root_v < n)) (PreH16 : (2 <= n)) (PreH17 : (n < INT_MAX)) (PreH18 : (1 <= m)) (PreH19 : (m < INT_MAX)) (PreH20 : (array_graph n m orig_u orig_v orig_w g )) (PreH21 : (KruskalEnv g )) (PreH22 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH23 : (kruskal_scan_state g edge_order (i + 1 ) chosen s_after )) (PreH24 : (kruskal_scan_phase g s_after chosen )) (PreH25 : (union_find_connectivity_matches_state g s_after repr_of_after )) (PreH26 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after )) (PreH27 : ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of_after )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition kruskal_safety_wit_14 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s_after: St) (repr_of_after: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < m)) (PreH3 : (0 <= chosen)) (PreH4 : (chosen <= (n - 1 ))) (PreH5 : (edge_u = (Znth i l_u 0))) (PreH6 : (edge_v = (Znth i l_v 0))) (PreH7 : (edge_w = (Znth i l_w 0))) (PreH8 : (0 <= edge_u)) (PreH9 : (edge_u < n)) (PreH10 : (0 <= edge_v)) (PreH11 : (edge_v < n)) (PreH12 : (0 <= root_u)) (PreH13 : (root_u < n)) (PreH14 : (0 <= root_v)) (PreH15 : (root_v < n)) (PreH16 : (2 <= n)) (PreH17 : (n < INT_MAX)) (PreH18 : (1 <= m)) (PreH19 : (m < INT_MAX)) (PreH20 : (array_graph n m orig_u orig_v orig_w g )) (PreH21 : (KruskalEnv g )) (PreH22 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH23 : (kruskal_scan_state g edge_order (i + 1 ) chosen s_after )) (PreH24 : (kruskal_scan_phase g s_after chosen )) (PreH25 : (union_find_connectivity_matches_state g s_after repr_of_after )) (PreH26 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after )) (PreH27 : ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of_after )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kruskal_entail_wit_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "chosen" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_4 (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval_2)
  **  (UF retval n repr_of )
  **  ((( &( "uf" ) )) # Ptr  |-> retval)
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  EX (l_u: (@list Z))  (l_v: (@list Z))  (l_w: (@list Z))  (edge_order: (@list Z))  (l_out_u: (@list Z))  (l_out_v: (@list Z))  (l_out_w: (@list Z))  (s: St)  (repr_of_2: (Z -> Z))  (i: Z)  (chosen: Z)  (uf: Z)  (out_u: Z)  (out_v: Z)  (out_w: Z) ,
  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of_2 ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of_2 )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z))  (PreH1 : (((@Zlength Z) (l_w1)) = m)) (PreH2 : (((@Zlength Z) (l_v1)) = m)) (PreH3 : (((@Zlength Z) (l_u1)) = m)) (PreH4 : (retval <> 0)) (PreH5 : (uf_initial n repr_of )) (PreH6 : (0 <= m)) (PreH7 : (m <= INT_MAX)) (PreH8 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH9 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH10 : (2 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (1 <= m)) (PreH13 : (m < INT_MAX)) (PreH14 : (array_graph n m orig_u orig_v orig_w g )) (PreH15 : (KruskalEnv g )) (PreH16 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH17 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (edge_order: (@list Z))  (s: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (after_sorted_edge_of_input ((@Zlength Z) (l_w1)) orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order 0 0 s ) ”
  &&  “ (kruskal_scan_phase g s 0 ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g 0 (@nil Z) (@nil Z) (@nil Z) s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  emp
).

Definition kruskal_entail_wit_2 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < n)) (PreH3 : (retval_2 = (repr_of ((Znth i l_v 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval < n)) (PreH6 : (retval = (repr_of ((Znth i l_u 0))))) (PreH7 : (chosen < (n - 1 ))) (PreH8 : (i < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= (n - 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (m < INT_MAX)) (PreH17 : (array_graph n m orig_u orig_v orig_w g )) (PreH18 : (KruskalEnv g )) (PreH19 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH20 : (kruskal_scan_state g edge_order i chosen s )) (PreH21 : (kruskal_scan_phase g s chosen )) (PreH22 : (union_find_connectivity_matches_state g s repr_of )) (PreH23 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH24 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full w m l_w )
  **  (IntArray.full v m l_v )
  **  (IntArray.full u m l_u )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_w_2: (@list Z))  (s_2: St)  (repr_of_2: (Z -> Z)) ,
  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (chosen < (n - 1 )) ”
  &&  “ ((Znth i l_u 0) = (Znth i l_u_2 0)) ”
  &&  “ ((Znth i l_v 0) = (Znth i l_v_2 0)) ”
  &&  “ ((Znth i l_w 0) = (Znth i l_w_2 0)) ”
  &&  “ (0 <= (Znth i l_u 0)) ”
  &&  “ ((Znth i l_u 0) < n) ”
  &&  “ (0 <= (Znth i l_v 0)) ”
  &&  “ ((Znth i l_v 0) < n) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < n) ”
  &&  “ (retval = (repr_of_2 ((Znth i l_u 0)))) ”
  &&  “ (retval_2 = (repr_of_2 ((Znth i l_v 0)))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 i chosen s_2 ) ”
  &&  “ (kruskal_scan_phase g s_2 chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_2 repr_of_2 ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_2 ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of_2 )
  **  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  (IntArray.seg out_u 0 chosen l_out_u_2 )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v_2 )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w_2 )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < n)) (PreH3 : (retval_2 = (repr_of ((Znth i l_v 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval < n)) (PreH6 : (retval = (repr_of ((Znth i l_u 0))))) (PreH7 : (chosen < (n - 1 ))) (PreH8 : (i < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= (n - 1 ))) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (m < INT_MAX)) (PreH17 : (array_graph n m orig_u orig_v orig_w g )) (PreH18 : (KruskalEnv g )) (PreH19 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH20 : (kruskal_scan_state g edge_order i chosen s )) (PreH21 : (kruskal_scan_phase g s chosen )) (PreH22 : (union_find_connectivity_matches_state g s repr_of )) (PreH23 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH24 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (edge_order_2: (@list Z))  (s_2: St) ,
  “ (0 <= (Znth i l_u 0)) ”
  &&  “ ((Znth i l_u 0) < n) ”
  &&  “ (0 <= (Znth i l_v 0)) ”
  &&  “ ((Znth i l_v 0) < n) ”
  &&  “ ((repr_of ((Znth i l_u 0))) = (repr_of ((Znth i l_u 0)))) ”
  &&  “ ((repr_of ((Znth i l_v 0))) = (repr_of ((Znth i l_v 0)))) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 i chosen s_2 ) ”
  &&  “ (kruskal_scan_phase g s_2 chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_2 repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_2 ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X ) ”
  &&  emp
).

Definition kruskal_entail_wit_3 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z) (repr_of1: (Z -> Z))  (PreH1 : (uf_merge n repr_of edge_u edge_v repr_of1 )) (PreH2 : (root_u <> root_v)) (PreH3 : (0 <= i)) (PreH4 : (i < m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (chosen < (n - 1 ))) (PreH8 : (edge_u = (Znth i l_u 0))) (PreH9 : (edge_v = (Znth i l_v 0))) (PreH10 : (edge_w = (Znth i l_w 0))) (PreH11 : (0 <= edge_u)) (PreH12 : (edge_u < n)) (PreH13 : (0 <= edge_v)) (PreH14 : (edge_v < n)) (PreH15 : (0 <= root_u)) (PreH16 : (root_u < n)) (PreH17 : (0 <= root_v)) (PreH18 : (root_v < n)) (PreH19 : (root_u = (repr_of (edge_u)))) (PreH20 : (root_v = (repr_of (edge_v)))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g )) (PreH26 : (KruskalEnv g )) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH28 : (kruskal_scan_state g edge_order i chosen s )) (PreH29 : (kruskal_scan_phase g s chosen )) (PreH30 : (union_find_connectivity_matches_state g s repr_of )) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH32 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of1 )
  **  (IntArray.seg out_w 0 (chosen + 1 ) ((@app Z) (l_out_w) (((@cons Z) (edge_w) ((@nil Z))))) )
  **  (IntArray.undef_seg out_w (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (chosen + 1 ) ((@app Z) (l_out_v) (((@cons Z) (edge_v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_w_2: (@list Z))  (l_out_u1: (@list Z))  (l_out_v1: (@list Z))  (l_out_w1: (@list Z))  (s_2: St)  (s_next: St)  (repr_of_2: (Z -> Z))  (repr_of1_2: (Z -> Z))  (e: Z) ,
  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (1 <= (chosen + 1 )) ”
  &&  “ ((chosen + 1 ) <= (n - 1 )) ”
  &&  “ (root_u <> root_v) ”
  &&  “ (edge_u = (Znth i l_u_2 0)) ”
  &&  “ (edge_v = (Znth i l_v_2 0)) ”
  &&  “ (edge_w = (Znth i l_w_2 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (root_u = (repr_of_2 (edge_u))) ”
  &&  “ (root_v = (repr_of_2 (edge_v))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 i ((chosen + 1 ) - 1 ) s_2 ) ”
  &&  “ (kruskal_scan_phase g s_2 ((chosen + 1 ) - 1 ) ) ”
  &&  “ (union_find_connectivity_matches_state g s_2 repr_of_2 ) ”
  &&  “ (output_prefix_matches_state g ((chosen + 1 ) - 1 ) l_out_u_2 l_out_v_2 l_out_w_2 s_2 ) ”
  &&  “ (uf_different_class repr_of_2 edge_u edge_v ) ”
  &&  “ (selected_edge_is_min_edge g edge_order_2 i s_2 e ) ”
  &&  “ (selected_edge_pair g e edge_u edge_v ) ”
  &&  “ (selected_edge_add_to_mst s_2 s_next edge_u edge_v e ) ”
  &&  “ (uf_merge n repr_of_2 edge_u edge_v repr_of1_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) (chosen + 1 ) s_next ) ”
  &&  “ (kruskal_scan_phase g s_next (chosen + 1 ) ) ”
  &&  “ (union_find_connectivity_matches_state g s_next repr_of1_2 ) ”
  &&  “ (output_prefix_matches_state g (chosen + 1 ) l_out_u1 l_out_v1 l_out_w1 s_next ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of1_2 )
  **  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  (IntArray.seg out_u 0 (chosen + 1 ) l_out_u1 )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (chosen + 1 ) l_out_v1 )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_w 0 (chosen + 1 ) l_out_w1 )
  **  (IntArray.undef_seg out_w (chosen + 1 ) (n - 1 ) )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (repr_of1: (Z -> Z))  (PreH1 : (uf_merge n repr_of edge_u edge_v repr_of1 )) (PreH2 : (root_u <> root_v)) (PreH3 : (0 <= i)) (PreH4 : (i < m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (chosen < (n - 1 ))) (PreH8 : (edge_u = (Znth i l_u 0))) (PreH9 : (edge_v = (Znth i l_v 0))) (PreH10 : (edge_w = (Znth i l_w 0))) (PreH11 : (0 <= edge_u)) (PreH12 : (edge_u < n)) (PreH13 : (0 <= edge_v)) (PreH14 : (edge_v < n)) (PreH15 : (0 <= root_u)) (PreH16 : (root_u < n)) (PreH17 : (0 <= root_v)) (PreH18 : (root_v < n)) (PreH19 : (root_u = (repr_of (edge_u)))) (PreH20 : (root_v = (repr_of (edge_v)))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g )) (PreH26 : (KruskalEnv g )) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH28 : (kruskal_scan_state g edge_order i chosen s )) (PreH29 : (kruskal_scan_phase g s chosen )) (PreH30 : (union_find_connectivity_matches_state g s repr_of )) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH32 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (edge_order_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_w_2: (@list Z))  (s_2: St)  (s_next: St)  (repr_of_2: (Z -> Z))  (e: Z) ,
  “ (1 <= (chosen + 1 )) ”
  &&  “ ((chosen + 1 ) <= (n - 1 )) ”
  &&  “ ((repr_of (edge_u)) = (repr_of_2 ((Znth i l_u 0)))) ”
  &&  “ ((repr_of (edge_v)) = (repr_of_2 ((Znth i l_v 0)))) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 i ((chosen + 1 ) - 1 ) s_2 ) ”
  &&  “ (kruskal_scan_phase g s_2 ((chosen + 1 ) - 1 ) ) ”
  &&  “ (union_find_connectivity_matches_state g s_2 repr_of_2 ) ”
  &&  “ (output_prefix_matches_state g ((chosen + 1 ) - 1 ) l_out_u_2 l_out_v_2 l_out_w_2 s_2 ) ”
  &&  “ (uf_different_class repr_of_2 (Znth i l_u 0) (Znth i l_v 0) ) ”
  &&  “ (selected_edge_is_min_edge g edge_order_2 i s_2 e ) ”
  &&  “ (selected_edge_pair g e (Znth i l_u 0) (Znth i l_v 0) ) ”
  &&  “ (selected_edge_add_to_mst s_2 s_next (Znth i l_u 0) (Znth i l_v 0) e ) ”
  &&  “ (uf_merge n repr_of_2 (Znth i l_u 0) (Znth i l_v 0) repr_of1 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) (chosen + 1 ) s_next ) ”
  &&  “ (kruskal_scan_phase g s_next (chosen + 1 ) ) ”
  &&  “ (union_find_connectivity_matches_state g s_next repr_of1 ) ”
  &&  “ (output_prefix_matches_state g (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) ((Znth i l_u 0)) ((@nil Z))))) ((@app Z) (l_out_v) (((@cons Z) ((Znth i l_v 0)) ((@nil Z))))) ((@app Z) (l_out_w) (((@cons Z) ((Znth i l_w 0)) ((@nil Z))))) s_next ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X ) ”
  &&  emp
).

Definition kruskal_entail_wit_4 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (root_u = root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_w_2: (@list Z))  (s_2: St)  (repr_of_2: (Z -> Z)) ,
  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (root_u = root_v) ”
  &&  “ (edge_u = (Znth i l_u_2 0)) ”
  &&  “ (edge_v = (Znth i l_v_2 0)) ”
  &&  “ (edge_w = (Znth i l_w_2 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (root_u = (repr_of_2 (edge_u))) ”
  &&  “ (root_v = (repr_of_2 (edge_v))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 i chosen s_2 ) ”
  &&  “ (kruskal_scan_phase g s_2 chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_2 repr_of_2 ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_2 ) ”
  &&  “ (uf_same_class repr_of_2 edge_u edge_v ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) chosen s_2 ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of_2 )
  **  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  (IntArray.seg out_u 0 chosen l_out_u_2 )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v_2 )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w_2 )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z)  (PreH1 : (root_u = root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (edge_order_2: (@list Z))  (s_2: St) ,
  “ ((repr_of (edge_v)) = (repr_of ((Znth i l_u 0)))) ”
  &&  “ ((repr_of (edge_v)) = (repr_of ((Znth i l_v 0)))) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 i chosen s_2 ) ”
  &&  “ (kruskal_scan_phase g s_2 chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_2 repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_2 ) ”
  &&  “ (uf_same_class repr_of (Znth i l_u 0) (Znth i l_v 0) ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) chosen s_2 ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X ) ”
  &&  emp
).

Definition kruskal_entail_wit_5_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (l_out_u1: (@list Z)) (l_out_v1: (@list Z)) (l_out_w1: (@list Z)) (s: St) (s_next: St) (repr_of: (Z -> Z)) (repr_of1: (Z -> Z)) (e: Z) (i: Z) (chosen: Z) (root_u: Z) (root_v: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < m)) (PreH3 : (1 <= chosen)) (PreH4 : (chosen <= (n - 1 ))) (PreH5 : (root_u <> root_v)) (PreH6 : (edge_u = (Znth i l_u 0))) (PreH7 : (edge_v = (Znth i l_v 0))) (PreH8 : (edge_w = (Znth i l_w 0))) (PreH9 : (0 <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : (0 <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : (0 <= root_u)) (PreH14 : (root_u < n)) (PreH15 : (0 <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g )) (PreH24 : (KruskalEnv g )) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH26 : (kruskal_scan_state g edge_order i (chosen - 1 ) s )) (PreH27 : (kruskal_scan_phase g s (chosen - 1 ) )) (PreH28 : (union_find_connectivity_matches_state g s repr_of )) (PreH29 : (output_prefix_matches_state g (chosen - 1 ) l_out_u l_out_v l_out_w s )) (PreH30 : (uf_different_class repr_of edge_u edge_v )) (PreH31 : (selected_edge_is_min_edge g edge_order i s e )) (PreH32 : (selected_edge_pair g e edge_u edge_v )) (PreH33 : (selected_edge_add_to_mst s s_next edge_u edge_v e )) (PreH34 : (uf_merge n repr_of edge_u edge_v repr_of1 )) (PreH35 : (kruskal_scan_state g edge_order (i + 1 ) chosen s_next )) (PreH36 : (kruskal_scan_phase g s_next chosen )) (PreH37 : (union_find_connectivity_matches_state g s_next repr_of1 )) (PreH38 : (output_prefix_matches_state g chosen l_out_u1 l_out_v1 l_out_w1 s_next )) (PreH39 : ((@safeExec St unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X )),
  (UF uf n repr_of1 )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u1 )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v1 )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w1 )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_w_2: (@list Z))  (s_after: St)  (repr_of_after: (Z -> Z)) ,
  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (edge_u = (Znth i l_u_2 0)) ”
  &&  “ (edge_v = (Znth i l_v_2 0)) ”
  &&  “ (edge_w = (Znth i l_w_2 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) chosen s_after ) ”
  &&  “ (kruskal_scan_phase g s_after chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_after repr_of_after ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_after ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of_after )
  **  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  (IntArray.seg out_u 0 chosen l_out_u_2 )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v_2 )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w_2 )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (l_out_u1: (@list Z)) (l_out_v1: (@list Z)) (l_out_w1: (@list Z)) (s: St) (s_next: St) (repr_of: (Z -> Z)) (repr_of1: (Z -> Z)) (e: Z) (i: Z) (chosen: Z) (root_u: Z) (root_v: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < m)) (PreH3 : (1 <= chosen)) (PreH4 : (chosen <= (n - 1 ))) (PreH5 : (root_u <> root_v)) (PreH6 : (edge_u = (Znth i l_u 0))) (PreH7 : (edge_v = (Znth i l_v 0))) (PreH8 : (edge_w = (Znth i l_w 0))) (PreH9 : (0 <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : (0 <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : (0 <= root_u)) (PreH14 : (root_u < n)) (PreH15 : (0 <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g )) (PreH24 : (KruskalEnv g )) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH26 : (kruskal_scan_state g edge_order i (chosen - 1 ) s )) (PreH27 : (kruskal_scan_phase g s (chosen - 1 ) )) (PreH28 : (union_find_connectivity_matches_state g s repr_of )) (PreH29 : (output_prefix_matches_state g (chosen - 1 ) l_out_u l_out_v l_out_w s )) (PreH30 : (uf_different_class repr_of edge_u edge_v )) (PreH31 : (selected_edge_is_min_edge g edge_order i s e )) (PreH32 : (selected_edge_pair g e edge_u edge_v )) (PreH33 : (selected_edge_add_to_mst s s_next edge_u edge_v e )) (PreH34 : (uf_merge n repr_of edge_u edge_v repr_of1 )) (PreH35 : (kruskal_scan_state g edge_order (i + 1 ) chosen s_next )) (PreH36 : (kruskal_scan_phase g s_next chosen )) (PreH37 : (union_find_connectivity_matches_state g s_next repr_of1 )) (PreH38 : (output_prefix_matches_state g chosen l_out_u1 l_out_v1 l_out_w1 s_next )) (PreH39 : ((@safeExec St unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (edge_order_2: (@list Z))  (s_after: St) ,
  “ (0 <= chosen) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) chosen s_after ) ”
  &&  “ (kruskal_scan_phase g s_after chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_after repr_of1 ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u1 l_out_v1 l_out_w1 s_after ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X ) ”
  &&  emp
).

Definition kruskal_entail_wit_5_2 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (root_u: Z) (root_v: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < m)) (PreH3 : (0 <= chosen)) (PreH4 : (chosen <= (n - 1 ))) (PreH5 : (root_u = root_v)) (PreH6 : (edge_u = (Znth i l_u 0))) (PreH7 : (edge_v = (Znth i l_v 0))) (PreH8 : (edge_w = (Znth i l_w 0))) (PreH9 : (0 <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : (0 <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : (0 <= root_u)) (PreH14 : (root_u < n)) (PreH15 : (0 <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g )) (PreH24 : (KruskalEnv g )) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH26 : (kruskal_scan_state g edge_order i chosen s )) (PreH27 : (kruskal_scan_phase g s chosen )) (PreH28 : (union_find_connectivity_matches_state g s repr_of )) (PreH29 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH30 : (uf_same_class repr_of edge_u edge_v )) (PreH31 : (kruskal_scan_state g edge_order (i + 1 ) chosen s )) (PreH32 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_w_2: (@list Z))  (s_after: St)  (repr_of_after: (Z -> Z)) ,
  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (edge_u = (Znth i l_u_2 0)) ”
  &&  “ (edge_v = (Znth i l_v_2 0)) ”
  &&  “ (edge_w = (Znth i l_w_2 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) chosen s_after ) ”
  &&  “ (kruskal_scan_phase g s_after chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_after repr_of_after ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_after ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of_after )
  **  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  (IntArray.seg out_u 0 chosen l_out_u_2 )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v_2 )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w_2 )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (root_u: Z) (root_v: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < m)) (PreH3 : (0 <= chosen)) (PreH4 : (chosen <= (n - 1 ))) (PreH5 : (root_u = root_v)) (PreH6 : (edge_u = (Znth i l_u 0))) (PreH7 : (edge_v = (Znth i l_v 0))) (PreH8 : (edge_w = (Znth i l_w 0))) (PreH9 : (0 <= edge_u)) (PreH10 : (edge_u < n)) (PreH11 : (0 <= edge_v)) (PreH12 : (edge_v < n)) (PreH13 : (0 <= root_u)) (PreH14 : (root_u < n)) (PreH15 : (0 <= root_v)) (PreH16 : (root_v < n)) (PreH17 : (root_u = (repr_of (edge_u)))) (PreH18 : (root_v = (repr_of (edge_v)))) (PreH19 : (2 <= n)) (PreH20 : (n < INT_MAX)) (PreH21 : (1 <= m)) (PreH22 : (m < INT_MAX)) (PreH23 : (array_graph n m orig_u orig_v orig_w g )) (PreH24 : (KruskalEnv g )) (PreH25 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH26 : (kruskal_scan_state g edge_order i chosen s )) (PreH27 : (kruskal_scan_phase g s chosen )) (PreH28 : (union_find_connectivity_matches_state g s repr_of )) (PreH29 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH30 : (uf_same_class repr_of edge_u edge_v )) (PreH31 : (kruskal_scan_state g edge_order (i + 1 ) chosen s )) (PreH32 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (edge_order_2: (@list Z))  (s_after: St) ,
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) chosen s_after ) ”
  &&  “ (kruskal_scan_phase g s_after chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s_after repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X ) ”
  &&  emp
).

Definition kruskal_entail_wit_6 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s_after: St) (repr_of_after: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < m)) (PreH3 : (0 <= chosen)) (PreH4 : (chosen <= (n - 1 ))) (PreH5 : (edge_u = (Znth i l_u 0))) (PreH6 : (edge_v = (Znth i l_v 0))) (PreH7 : (edge_w = (Znth i l_w 0))) (PreH8 : (0 <= edge_u)) (PreH9 : (edge_u < n)) (PreH10 : (0 <= edge_v)) (PreH11 : (edge_v < n)) (PreH12 : (0 <= root_u)) (PreH13 : (root_u < n)) (PreH14 : (0 <= root_v)) (PreH15 : (root_v < n)) (PreH16 : (2 <= n)) (PreH17 : (n < INT_MAX)) (PreH18 : (1 <= m)) (PreH19 : (m < INT_MAX)) (PreH20 : (array_graph n m orig_u orig_v orig_w g )) (PreH21 : (KruskalEnv g )) (PreH22 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH23 : (kruskal_scan_state g edge_order (i + 1 ) chosen s_after )) (PreH24 : (kruskal_scan_phase g s_after chosen )) (PreH25 : (union_find_connectivity_matches_state g s_after repr_of_after )) (PreH26 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after )) (PreH27 : ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X )),
  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of_after )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_w_2: (@list Z))  (s: St)  (repr_of: (Z -> Z))  (i_2: Z)  (chosen_2: Z)  (uf_2: Z)  (out_u_2: Z)  (out_v_2: Z)  (out_w_2: Z) ,
  “ (0 <= i_2) ”
  &&  “ (i_2 <= m) ”
  &&  “ (0 <= chosen_2) ”
  &&  “ (chosen_2 <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 i_2 chosen_2 s ) ”
  &&  “ (kruskal_scan_phase g s chosen_2 ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen_2 l_out_u_2 l_out_v_2 l_out_w_2 s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen_2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf_2)
  **  (UF uf_2 n repr_of )
  **  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u_2)
  **  (IntArray.seg out_u_2 0 chosen_2 l_out_u_2 )
  **  (IntArray.undef_seg out_u_2 chosen_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v_2)
  **  (IntArray.seg out_v_2 0 chosen_2 l_out_v_2 )
  **  (IntArray.undef_seg out_v_2 chosen_2 (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w_2)
  **  (IntArray.seg out_w_2 0 chosen_2 l_out_w_2 )
  **  (IntArray.undef_seg out_w_2 chosen_2 (n - 1 ) )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s_after: St) (repr_of_after: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z)  (PreH1 : (((@Zlength Z) (l_out_w)) = (chosen - 0 ))) (PreH2 : (((@Zlength Z) (l_out_v)) = (chosen - 0 ))) (PreH3 : (((@Zlength Z) (l_out_u)) = (chosen - 0 ))) (PreH4 : (((@Zlength Z) (l_w)) = m)) (PreH5 : (((@Zlength Z) (l_v)) = m)) (PreH6 : (((@Zlength Z) (l_u)) = m)) (PreH7 : (0 <= i)) (PreH8 : (i < m)) (PreH9 : (0 <= chosen)) (PreH10 : (chosen <= (n - 1 ))) (PreH11 : (edge_u = (Znth i l_u 0))) (PreH12 : (edge_v = (Znth i l_v 0))) (PreH13 : (edge_w = (Znth i l_w 0))) (PreH14 : (0 <= edge_u)) (PreH15 : (edge_u < n)) (PreH16 : (0 <= edge_v)) (PreH17 : (edge_v < n)) (PreH18 : (0 <= root_u)) (PreH19 : (root_u < n)) (PreH20 : (0 <= root_v)) (PreH21 : (root_v < n)) (PreH22 : (2 <= n)) (PreH23 : (n < INT_MAX)) (PreH24 : (1 <= m)) (PreH25 : (m < INT_MAX)) (PreH26 : (array_graph n m orig_u orig_v orig_w g )) (PreH27 : (KruskalEnv g )) (PreH28 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH29 : (kruskal_scan_state g edge_order (i + 1 ) chosen s_after )) (PreH30 : (kruskal_scan_phase g s_after chosen )) (PreH31 : (union_find_connectivity_matches_state g s_after repr_of_after )) (PreH32 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s_after )) (PreH33 : ((@safeExec St unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (edge_order_2: (@list Z))  (s: St) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (l_w))) ”
  &&  “ (after_sorted_edge_of_input ((@Zlength Z) (l_w)) orig_u orig_v orig_w l_u l_v l_w edge_order_2 ) ”
  &&  “ (kruskal_scan_state g edge_order_2 (i + 1 ) chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of_after ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  emp
).

Definition kruskal_return_wit_1 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i >= m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> out_u)
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> out_v)
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> out_w)
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G)  (retval_ru: Z)  (retval_rv: Z)  (retval_rw: Z) ,
  “ ((@safeExec St unit) (kruskal_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (i >= m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  EX (edge_order_2: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G) ,
  “ ((@safeExec St unit) (kruskal_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order_2 ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full out_u (n - 1 ) lru )
  **  (IntArray.full out_v (n - 1 ) lrv )
  **  (IntArray.full out_w (n - 1 ) lrw )
).

Definition kruskal_return_wit_2 :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (chosen >= (n - 1 ))) (PreH3 : (i < m)) (PreH4 : (0 <= i)) (PreH5 : (i <= m)) (PreH6 : (0 <= chosen)) (PreH7 : (chosen <= (n - 1 ))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (m < INT_MAX)) (PreH12 : (array_graph n m orig_u orig_v orig_w g )) (PreH13 : (KruskalEnv g )) (PreH14 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH15 : (kruskal_scan_state g edge_order i chosen s )) (PreH16 : (kruskal_scan_phase g s chosen )) (PreH17 : (union_find_connectivity_matches_state g s repr_of )) (PreH18 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH19 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> out_u)
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> out_v)
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> out_w)
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.seg out_w 0 chosen l_out_w )
|--
  EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G)  (retval_ru: Z)  (retval_rv: Z)  (retval_rw: Z) ,
  “ ((@safeExec St unit) (kruskal_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (chosen >= (n - 1 ))) (PreH3 : (i < m)) (PreH4 : (0 <= i)) (PreH5 : (i <= m)) (PreH6 : (0 <= chosen)) (PreH7 : (chosen <= (n - 1 ))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (m < INT_MAX)) (PreH12 : (array_graph n m orig_u orig_v orig_w g )) (PreH13 : (KruskalEnv g )) (PreH14 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH15 : (kruskal_scan_state g edge_order i chosen s )) (PreH16 : (kruskal_scan_phase g s chosen )) (PreH17 : (union_find_connectivity_matches_state g s repr_of )) (PreH18 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH19 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  TT && emp 
|--
  EX (rg: G) ,
  “ ((@safeExec St unit) (kruskal_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (kruskal_result_graph_matches_array l_out_u l_out_v l_out_w g rg ) ”
  &&  emp
).

Definition kruskal_partial_solve_wit_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (m < INT_MAX)) (PreH5 : (array_graph n m orig_u orig_v orig_w g )) (PreH6 : (KruskalEnv g )) (PreH7 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH8 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  (IntArray.full u m orig_u )
  **  (IntArray.full v m orig_v )
  **  (IntArray.full w m orig_w )
|--
  “ (0 <= m) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X ) ”
  &&  (IntArray.full u m orig_u )
  **  (IntArray.full v m orig_v )
  **  (IntArray.full w m orig_w )
.

Definition kruskal_partial_solve_wit_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z))  (PreH1 : (0 <= m)) (PreH2 : (m <= INT_MAX)) (PreH3 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH4 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (m < INT_MAX)) (PreH9 : (array_graph n m orig_u orig_v orig_w g )) (PreH10 : (KruskalEnv g )) (PreH11 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH12 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
|--
  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation (Zrange (0) (m)) edge_order1 ) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X ) ”
  &&  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
.

Definition kruskal_partial_solve_wit_3 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z))  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  (UF retval n repr_of )
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
|--
  “ ((n - 1 ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (uf_initial n repr_of ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation (Zrange (0) (m)) edge_order1 ) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X ) ”
  &&  (UF retval n repr_of )
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
.

Definition kruskal_partial_solve_wit_4 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (UF retval n repr_of )
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
|--
  “ ((n - 1 ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (uf_initial n repr_of ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation (Zrange (0) (m)) edge_order1 ) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X ) ”
  &&  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (UF retval n repr_of )
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
.

Definition kruskal_partial_solve_wit_5 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u1: (@list Z)) (l_v1: (@list Z)) (l_w1: (@list Z)) (edge_order1: (@list Z)) (retval: Z) (repr_of: (Z -> Z)) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval <> 0)) (PreH2 : (uf_initial n repr_of )) (PreH3 : (0 <= m)) (PreH4 : (m <= INT_MAX)) (PreH5 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 )) (PreH6 : (Permutation (Zrange (0) (m)) edge_order1 )) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) )) (PreH14 : ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X )),
  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (UF retval n repr_of )
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
|--
  “ ((n - 1 ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (uf_initial n repr_of ) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= INT_MAX) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 ) ”
  &&  “ (Permutation (Zrange (0) (m)) edge_order1 ) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X ) ”
  &&  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (UF retval n repr_of )
  **  (IntArray.full u m l_u1 )
  **  (IntArray.full v m l_v1 )
  **  (IntArray.full w m l_w1 )
.

Definition kruskal_partial_solve_wit_6 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (chosen < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (chosen < (n - 1 )) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (((u + (i * sizeof(INT)))) # Int  |-> (Znth i l_u 0))
  **  (IntArray.missing_i u i 0 m l_u )
  **  (UF uf n repr_of )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_7 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (chosen < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.full u m l_u )
  **  (UF uf n repr_of )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (chosen < (n - 1 )) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (((v + (i * sizeof(INT)))) # Int  |-> (Znth i l_v 0))
  **  (IntArray.missing_i v i 0 m l_v )
  **  (IntArray.full u m l_u )
  **  (UF uf n repr_of )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_8 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (chosen < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.full v m l_v )
  **  (IntArray.full u m l_u )
  **  (UF uf n repr_of )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (chosen < (n - 1 )) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (((w + (i * sizeof(INT)))) # Int  |-> (Znth i l_w 0))
  **  (IntArray.missing_i w i 0 m l_w )
  **  (IntArray.full v m l_v )
  **  (IntArray.full u m l_u )
  **  (UF uf n repr_of )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_9_pure :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (chosen < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ ((Znth i l_u 0) < n) ”
  &&  “ (0 <= (Znth i l_u 0)) ”
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u 0) <= INT_MAX)) (PreH6 : ((Znth i l_v 0) <= INT_MAX)) (PreH7 : ((Znth i l_w 0) <= INT_MAX)) (PreH8 : (n >= INT_MIN)) (PreH9 : (chosen >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : ((Znth i l_u 0) >= INT_MIN)) (PreH13 : ((Znth i l_v 0) >= INT_MIN)) (PreH14 : ((Znth i l_w 0) >= INT_MIN)) (PreH15 : (chosen < (n - 1 ))) (PreH16 : (i < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (0 <= chosen)) (PreH20 : (chosen <= (n - 1 ))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g )) (PreH26 : (KruskalEnv g )) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH28 : (kruskal_scan_state g edge_order i chosen s )) (PreH29 : (kruskal_scan_phase g s chosen )) (PreH30 : (union_find_connectivity_matches_state g s repr_of )) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH32 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (0 <= (Znth i l_u 0)) ”
  &&  “ ((Znth i l_u 0) < n) ”
).

Definition kruskal_partial_solve_wit_9_pure_split_goal_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u 0) <= INT_MAX)) (PreH6 : ((Znth i l_v 0) <= INT_MAX)) (PreH7 : ((Znth i l_w 0) <= INT_MAX)) (PreH8 : (n >= INT_MIN)) (PreH9 : (chosen >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : ((Znth i l_u 0) >= INT_MIN)) (PreH13 : ((Znth i l_v 0) >= INT_MIN)) (PreH14 : ((Znth i l_w 0) >= INT_MIN)) (PreH15 : (chosen < (n - 1 ))) (PreH16 : (i < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (0 <= chosen)) (PreH20 : (chosen <= (n - 1 ))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g )) (PreH26 : (KruskalEnv g )) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH28 : (kruskal_scan_state g edge_order i chosen s )) (PreH29 : (kruskal_scan_phase g s chosen )) (PreH30 : (union_find_connectivity_matches_state g s repr_of )) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH32 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (0 <= (Znth i l_u 0)) ”
.

Definition kruskal_partial_solve_wit_9_pure_split_goal_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u 0) <= INT_MAX)) (PreH6 : ((Znth i l_v 0) <= INT_MAX)) (PreH7 : ((Znth i l_w 0) <= INT_MAX)) (PreH8 : (n >= INT_MIN)) (PreH9 : (chosen >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : ((Znth i l_u 0) >= INT_MIN)) (PreH13 : ((Znth i l_v 0) >= INT_MIN)) (PreH14 : ((Znth i l_w 0) >= INT_MIN)) (PreH15 : (chosen < (n - 1 ))) (PreH16 : (i < m)) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (0 <= chosen)) (PreH20 : (chosen <= (n - 1 ))) (PreH21 : (2 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (1 <= m)) (PreH24 : (m < INT_MAX)) (PreH25 : (array_graph n m orig_u orig_v orig_w g )) (PreH26 : (KruskalEnv g )) (PreH27 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH28 : (kruskal_scan_state g edge_order i chosen s )) (PreH29 : (kruskal_scan_phase g s chosen )) (PreH30 : (union_find_connectivity_matches_state g s repr_of )) (PreH31 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH32 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  (UF uf n repr_of )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ ((Znth i l_u 0) < n) ”
.

Definition kruskal_partial_solve_wit_9_aux :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (chosen < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.full w m l_w )
  **  (IntArray.full v m l_v )
  **  (IntArray.full u m l_u )
  **  (UF uf n repr_of )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (0 <= (Znth i l_u 0)) ”
  &&  “ ((Znth i l_u 0) < n) ”
  &&  “ (chosen < (n - 1 )) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of )
  **  (IntArray.full w m l_w )
  **  (IntArray.full v m l_v )
  **  (IntArray.full u m l_u )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_9 := kruskal_partial_solve_wit_9_pure -> kruskal_partial_solve_wit_9_aux.

Definition kruskal_partial_solve_wit_10_pure :=
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < n)) (PreH3 : (retval = (repr_of ((Znth i l_u 0))))) (PreH4 : (chosen < (n - 1 ))) (PreH5 : (i < m)) (PreH6 : (0 <= i)) (PreH7 : (i <= m)) (PreH8 : (0 <= chosen)) (PreH9 : (chosen <= (n - 1 ))) (PreH10 : (2 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (1 <= m)) (PreH13 : (m < INT_MAX)) (PreH14 : (array_graph n m orig_u orig_v orig_w g )) (PreH15 : (KruskalEnv g )) (PreH16 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH17 : (kruskal_scan_state g edge_order i chosen s )) (PreH18 : (kruskal_scan_phase g s chosen )) (PreH19 : (union_find_connectivity_matches_state g s repr_of )) (PreH20 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH21 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (UF uf n repr_of )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ ((Znth i l_v 0) < n) ”
  &&  “ (0 <= (Znth i l_v 0)) ”
) \/
(
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u 0) <= INT_MAX)) (PreH6 : ((Znth i l_v 0) <= INT_MAX)) (PreH7 : ((Znth i l_w 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (n >= INT_MIN)) (PreH10 : (chosen >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : ((Znth i l_u 0) >= INT_MIN)) (PreH14 : ((Znth i l_v 0) >= INT_MIN)) (PreH15 : ((Znth i l_w 0) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (0 <= retval)) (PreH18 : (retval < n)) (PreH19 : (retval = (repr_of ((Znth i l_u 0))))) (PreH20 : (chosen < (n - 1 ))) (PreH21 : (i < m)) (PreH22 : (0 <= i)) (PreH23 : (i <= m)) (PreH24 : (0 <= chosen)) (PreH25 : (chosen <= (n - 1 ))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (m < INT_MAX)) (PreH30 : (array_graph n m orig_u orig_v orig_w g )) (PreH31 : (KruskalEnv g )) (PreH32 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH33 : (kruskal_scan_state g edge_order i chosen s )) (PreH34 : (kruskal_scan_phase g s chosen )) (PreH35 : (union_find_connectivity_matches_state g s repr_of )) (PreH36 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH37 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (UF uf n repr_of )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (0 <= (Znth i l_v 0)) ”
  &&  “ ((Znth i l_v 0) < n) ”
).

Definition kruskal_partial_solve_wit_10_pure_split_goal_1 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u 0) <= INT_MAX)) (PreH6 : ((Znth i l_v 0) <= INT_MAX)) (PreH7 : ((Znth i l_w 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (n >= INT_MIN)) (PreH10 : (chosen >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : ((Znth i l_u 0) >= INT_MIN)) (PreH14 : ((Znth i l_v 0) >= INT_MIN)) (PreH15 : ((Znth i l_w 0) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (0 <= retval)) (PreH18 : (retval < n)) (PreH19 : (retval = (repr_of ((Znth i l_u 0))))) (PreH20 : (chosen < (n - 1 ))) (PreH21 : (i < m)) (PreH22 : (0 <= i)) (PreH23 : (i <= m)) (PreH24 : (0 <= chosen)) (PreH25 : (chosen <= (n - 1 ))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (m < INT_MAX)) (PreH30 : (array_graph n m orig_u orig_v orig_w g )) (PreH31 : (KruskalEnv g )) (PreH32 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH33 : (kruskal_scan_state g edge_order i chosen s )) (PreH34 : (kruskal_scan_phase g s chosen )) (PreH35 : (union_find_connectivity_matches_state g s repr_of )) (PreH36 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH37 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (UF uf n repr_of )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (0 <= (Znth i l_v 0)) ”
.

Definition kruskal_partial_solve_wit_10_pure_split_goal_2 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : ((Znth i l_u 0) <= INT_MAX)) (PreH6 : ((Znth i l_v 0) <= INT_MAX)) (PreH7 : ((Znth i l_w 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (n >= INT_MIN)) (PreH10 : (chosen >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : ((Znth i l_u 0) >= INT_MIN)) (PreH14 : ((Znth i l_v 0) >= INT_MIN)) (PreH15 : ((Znth i l_w 0) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (0 <= retval)) (PreH18 : (retval < n)) (PreH19 : (retval = (repr_of ((Znth i l_u 0))))) (PreH20 : (chosen < (n - 1 ))) (PreH21 : (i < m)) (PreH22 : (0 <= i)) (PreH23 : (i <= m)) (PreH24 : (0 <= chosen)) (PreH25 : (chosen <= (n - 1 ))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (m < INT_MAX)) (PreH30 : (array_graph n m orig_u orig_v orig_w g )) (PreH31 : (KruskalEnv g )) (PreH32 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH33 : (kruskal_scan_state g edge_order i chosen s )) (PreH34 : (kruskal_scan_phase g s chosen )) (PreH35 : (union_find_connectivity_matches_state g s repr_of )) (PreH36 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH37 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (UF uf n repr_of )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full w m l_w )
  **  ((( &( "edge_w" ) )) # Int  |-> (Znth i l_w 0))
  **  (IntArray.full v m l_v )
  **  ((( &( "edge_v" ) )) # Int  |-> (Znth i l_v 0))
  **  (IntArray.full u m l_u )
  **  ((( &( "edge_u" ) )) # Int  |-> (Znth i l_u 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "uf" ) )) # Ptr  |-> uf)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  ((( &( "out_w" ) )) # Ptr  |-> out_w)
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ ((Znth i l_v 0) < n) ”
.

Definition kruskal_partial_solve_wit_10_aux :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < n)) (PreH3 : (retval = (repr_of ((Znth i l_u 0))))) (PreH4 : (chosen < (n - 1 ))) (PreH5 : (i < m)) (PreH6 : (0 <= i)) (PreH7 : (i <= m)) (PreH8 : (0 <= chosen)) (PreH9 : (chosen <= (n - 1 ))) (PreH10 : (2 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (1 <= m)) (PreH13 : (m < INT_MAX)) (PreH14 : (array_graph n m orig_u orig_v orig_w g )) (PreH15 : (KruskalEnv g )) (PreH16 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH17 : (kruskal_scan_state g edge_order i chosen s )) (PreH18 : (kruskal_scan_phase g s chosen )) (PreH19 : (union_find_connectivity_matches_state g s repr_of )) (PreH20 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH21 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full w m l_w )
  **  (IntArray.full v m l_v )
  **  (IntArray.full u m l_u )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (0 <= (Znth i l_v 0)) ”
  &&  “ ((Znth i l_v 0) < n) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (retval = (repr_of ((Znth i l_u 0)))) ”
  &&  “ (chosen < (n - 1 )) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of )
  **  (IntArray.full w m l_w )
  **  (IntArray.full v m l_v )
  **  (IntArray.full u m l_u )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_10 := kruskal_partial_solve_wit_10_pure -> kruskal_partial_solve_wit_10_aux.

Definition kruskal_partial_solve_wit_11 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (root_u <> root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (root_u <> root_v) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (chosen < (n - 1 )) ”
  &&  “ (edge_u = (Znth i l_u 0)) ”
  &&  “ (edge_v = (Znth i l_v 0)) ”
  &&  “ (edge_w = (Znth i l_w 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (root_u = (repr_of (edge_u))) ”
  &&  “ (root_v = (repr_of (edge_v))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (((out_u + (chosen * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_12 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (root_u <> root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (root_u <> root_v) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (chosen < (n - 1 )) ”
  &&  “ (edge_u = (Znth i l_u 0)) ”
  &&  “ (edge_v = (Znth i l_v 0)) ”
  &&  “ (edge_w = (Znth i l_w 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (root_u = (repr_of (edge_u))) ”
  &&  “ (root_v = (repr_of (edge_v))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (((out_v + (chosen * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_13 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (root_u <> root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.seg out_v 0 (chosen + 1 ) ((@app Z) (l_out_v) (((@cons Z) (edge_v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (root_u <> root_v) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (chosen < (n - 1 )) ”
  &&  “ (edge_u = (Znth i l_u 0)) ”
  &&  “ (edge_v = (Znth i l_v 0)) ”
  &&  “ (edge_w = (Znth i l_w 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (root_u = (repr_of (edge_u))) ”
  &&  “ (root_v = (repr_of (edge_v))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (((out_w + (chosen * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_w (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (chosen + 1 ) ((@app Z) (l_out_v) (((@cons Z) (edge_v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_w 0 chosen l_out_w )
.

Definition kruskal_partial_solve_wit_14 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (edge_u: Z) (edge_v: Z) (edge_w: Z) (root_u: Z) (root_v: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (root_u <> root_v)) (PreH2 : (0 <= i)) (PreH3 : (i < m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (chosen < (n - 1 ))) (PreH7 : (edge_u = (Znth i l_u 0))) (PreH8 : (edge_v = (Znth i l_v 0))) (PreH9 : (edge_w = (Znth i l_w 0))) (PreH10 : (0 <= edge_u)) (PreH11 : (edge_u < n)) (PreH12 : (0 <= edge_v)) (PreH13 : (edge_v < n)) (PreH14 : (0 <= root_u)) (PreH15 : (root_u < n)) (PreH16 : (0 <= root_v)) (PreH17 : (root_v < n)) (PreH18 : (root_u = (repr_of (edge_u)))) (PreH19 : (root_v = (repr_of (edge_v)))) (PreH20 : (2 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (1 <= m)) (PreH23 : (m < INT_MAX)) (PreH24 : (array_graph n m orig_u orig_v orig_w g )) (PreH25 : (KruskalEnv g )) (PreH26 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH27 : (kruskal_scan_state g edge_order i chosen s )) (PreH28 : (kruskal_scan_phase g s chosen )) (PreH29 : (union_find_connectivity_matches_state g s repr_of )) (PreH30 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH31 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.seg out_w 0 (chosen + 1 ) ((@app Z) (l_out_w) (((@cons Z) (edge_w) ((@nil Z))))) )
  **  (IntArray.undef_seg out_w (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (chosen + 1 ) ((@app Z) (l_out_v) (((@cons Z) (edge_v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
|--
  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (root_u <> root_v) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (chosen < (n - 1 )) ”
  &&  “ (edge_u = (Znth i l_u 0)) ”
  &&  “ (edge_v = (Znth i l_v 0)) ”
  &&  “ (edge_w = (Znth i l_w 0)) ”
  &&  “ (0 <= edge_u) ”
  &&  “ (edge_u < n) ”
  &&  “ (0 <= edge_v) ”
  &&  “ (edge_v < n) ”
  &&  “ (0 <= root_u) ”
  &&  “ (root_u < n) ”
  &&  “ (0 <= root_v) ”
  &&  “ (root_v < n) ”
  &&  “ (root_u = (repr_of (edge_u))) ”
  &&  “ (root_v = (repr_of (edge_v))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of )
  **  (IntArray.seg out_w 0 (chosen + 1 ) ((@app Z) (l_out_w) (((@cons Z) (edge_w) ((@nil Z))))) )
  **  (IntArray.undef_seg out_w (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (chosen + 1 ) ((@app Z) (l_out_v) (((@cons Z) (edge_v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (chosen + 1 ) (n - 1 ) )
  **  (IntArray.seg out_u 0 (chosen + 1 ) ((@app Z) (l_out_u) (((@cons Z) (edge_u) ((@nil Z))))) )
  **  (IntArray.undef_seg out_u (chosen + 1 ) (n - 1 ) )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
.

Definition kruskal_partial_solve_wit_15 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g )) (PreH11 : (KruskalEnv g )) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH13 : (kruskal_scan_state g edge_order i chosen s )) (PreH14 : (kruskal_scan_phase g s chosen )) (PreH15 : (union_find_connectivity_matches_state g s repr_of )) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH17 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (i >= m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_16 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (uf: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (chosen >= (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (chosen >= (n - 1 )) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (UF uf n repr_of )
  **  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.seg out_w 0 chosen l_out_w )
.

Definition kruskal_partial_solve_wit_17 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (i >= m)) (PreH2 : (0 <= i)) (PreH3 : (i <= m)) (PreH4 : (0 <= chosen)) (PreH5 : (chosen <= (n - 1 ))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (m < INT_MAX)) (PreH10 : (array_graph n m orig_u orig_v orig_w g )) (PreH11 : (KruskalEnv g )) (PreH12 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH13 : (kruskal_scan_state g edge_order i chosen s )) (PreH14 : (kruskal_scan_phase g s chosen )) (PreH15 : (union_find_connectivity_matches_state g s repr_of )) (PreH16 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH17 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
|--
  “ (i >= m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.undef_seg out_u chosen (n - 1 ) )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.undef_seg out_v chosen (n - 1 ) )
  **  (IntArray.seg out_w 0 chosen l_out_w )
  **  (IntArray.undef_seg out_w chosen (n - 1 ) )
.

Definition kruskal_partial_solve_wit_18 :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (X: (unit -> (St -> Prop))) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) (l_u: (@list Z)) (l_v: (@list Z)) (l_w: (@list Z)) (edge_order: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_w: (@list Z)) (s: St) (repr_of: (Z -> Z)) (i: Z) (chosen: Z) (out_u: Z) (out_v: Z) (out_w: Z)  (PreH1 : (chosen >= (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (0 <= i)) (PreH4 : (i <= m)) (PreH5 : (0 <= chosen)) (PreH6 : (chosen <= (n - 1 ))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (m < INT_MAX)) (PreH11 : (array_graph n m orig_u orig_v orig_w g )) (PreH12 : (KruskalEnv g )) (PreH13 : (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order )) (PreH14 : (kruskal_scan_state g edge_order i chosen s )) (PreH15 : (kruskal_scan_phase g s chosen )) (PreH16 : (union_find_connectivity_matches_state g s repr_of )) (PreH17 : (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s )) (PreH18 : ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X )),
  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.seg out_w 0 chosen l_out_w )
|--
  “ (chosen >= (n - 1 )) ”
  &&  “ (i < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= (n - 1 )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_scan_state g edge_order i chosen s ) ”
  &&  “ (kruskal_scan_phase g s chosen ) ”
  &&  “ (union_find_connectivity_matches_state g s repr_of ) ”
  &&  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s ) ”
  &&  “ ((@safeExec St unit) (kruskal_state_is (s)) (KruskalProg (g)) X ) ”
  &&  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  (IntArray.seg out_u 0 chosen l_out_u )
  **  (IntArray.seg out_v 0 chosen l_out_v )
  **  (IntArray.seg out_w 0 chosen l_out_w )
.

(* Shallow FunAssertion specs for kruskal. *)
Definition kruskal_sig : FuncSig := ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype.

Definition kruskal_low_level_spec : naive_C_Rules.Spec kruskal_sig :=
  fun F =>
ALL (orig_u: (@list Z)),
ALL (orig_v: (@list Z)),
ALL (orig_w: (@list Z)),
ALL (g: G),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) =>
  (“ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g)) (KruskalProg (g)) X ) ”
  &&  (IntArray.full u m orig_u )
  **  (IntArray.full v m orig_v )
  **  (IntArray.full w m orig_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) retval =>
  (EX (l_u: (@list Z))  (l_v: (@list Z))  (l_w: (@list Z))  (edge_order: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G)  (retval_ru: Z)  (retval_rv: Z)  (retval_rw: Z) ,
  “ ((@safeExec St unit) (kruskal_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )))
  F.

Definition kruskal_high_level_spec : naive_C_Rules.Spec kruskal_sig :=
  fun F =>
ALL (orig_u: (@list Z)),
ALL (orig_v: (@list Z)),
ALL (orig_w: (@list Z)),
ALL (g: G),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) =>
  (“ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  (IntArray.full u m orig_u )
  **  (IntArray.full v m orig_v )
  **  (IntArray.full w m orig_w )))
  (fun '((_ as u), ((_ as v), ((_ as w), ((_ as n), (_ as m))))) retval =>
  (EX (l_u: (@list Z))  (l_v: (@list Z))  (l_w: (@list Z))  (edge_order: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G)  (retval_ru: Z)  (retval_rv: Z)  (retval_rw: Z) ,
  “ (return_is_mst g rg ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )))
  F.

Definition kruskal_low_level_spec_entail_high_level_spec :=
forall (orig_u: (@list Z)) (orig_v: (@list Z)) (orig_w: (@list Z)) (g: G) (u: Z) (v: Z) (w: Z) (n: Z) (m: Z) ,
  (“ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u orig_v orig_w g ) ”
  &&  “ (KruskalEnv g ) ”
  &&  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange (0) (m)) ) ”
  &&  (IntArray.full u m orig_u )
  **  (IntArray.full v m orig_v )
  **  (IntArray.full w m orig_w ))
|--
EX (orig_u_2: (@list Z)) (orig_v_2: (@list Z)) (orig_w_2: (@list Z)) (g_2: G) (X: (unit -> (St -> Prop))) ,
  (“ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (array_graph n m orig_u_2 orig_v_2 orig_w_2 g_2 ) ”
  &&  “ (KruskalEnv g_2 ) ”
  &&  “ (edge_arrays_ordered_by m orig_u_2 orig_v_2 orig_w_2 orig_u_2 orig_v_2 orig_w_2 (Zrange (0) (m)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g_2)) (KruskalProg (g_2)) X ) ”
  &&  (IntArray.full u m orig_u_2 )
  **  (IntArray.full v m orig_v_2 )
  **  (IntArray.full w m orig_w_2 ))
  **
  (ALL (retval: Z),
  (EX (l_u_2: (@list Z))  (l_v_2: (@list Z))  (l_w_2: (@list Z))  (edge_order_2: (@list Z))  (lru_2: (@list Z))  (lrv_2: (@list Z))  (lrw_2: (@list Z))  (rg_2: G)  (retval_ru_2: Z)  (retval_rv_2: Z)  (retval_rw_2: Z) ,
  “ ((@safeExec St unit) (kruskal_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (after_sorted_edge_of_input m orig_u_2 orig_v_2 orig_w_2 l_u_2 l_v_2 l_w_2 edge_order_2 ) ”
  &&  “ (kruskal_result_graph_matches_array lru_2 lrv_2 lrw_2 g_2 rg_2 ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u_2 )
  **  (IntArray.full v m l_v_2 )
  **  (IntArray.full w m l_w_2 )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru_2)
  **  (IntArray.full retval_ru_2 (n - 1 ) lru_2 )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv_2)
  **  (IntArray.full retval_rv_2 (n - 1 ) lrv_2 )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw_2)
  **  (IntArray.full retval_rw_2 (n - 1 ) lrw_2 ))
  -*
  (EX (l_u: (@list Z))  (l_v: (@list Z))  (l_w: (@list Z))  (edge_order: (@list Z))  (lru: (@list Z))  (lrv: (@list Z))  (lrw: (@list Z))  (rg: G)  (retval_ru: Z)  (retval_rv: Z)  (retval_rw: Z) ,
  “ (return_is_mst g rg ) ”
  &&  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order ) ”
  &&  “ (kruskal_result_graph_matches_array lru lrv lrw g rg ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full u m l_u )
  **  (IntArray.full v m l_v )
  **  (IntArray.full w m l_w )
  **  ((&((retval)  # "mst_tree" ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.

Axiom proof_of_swap_int_return_wit_1 : swap_int_return_wit_1.
Axiom proof_of_swap_edge_entail_wit_1 : swap_edge_entail_wit_1.
Axiom proof_of_swap_edge_entail_wit_2 : swap_edge_entail_wit_2.
Axiom proof_of_swap_edge_return_wit_1 : swap_edge_return_wit_1.
Axiom proof_of_swap_edge_return_wit_2 : swap_edge_return_wit_2.
Axiom proof_of_swap_edge_return_wit_3 : swap_edge_return_wit_3.
Axiom proof_of_swap_edge_partial_solve_wit_1_pure : swap_edge_partial_solve_wit_1_pure.
Axiom proof_of_swap_edge_partial_solve_wit_1 : swap_edge_partial_solve_wit_1.
Axiom proof_of_swap_edge_partial_solve_wit_2_pure : swap_edge_partial_solve_wit_2_pure.
Axiom proof_of_swap_edge_partial_solve_wit_2 : swap_edge_partial_solve_wit_2.
Axiom proof_of_swap_edge_partial_solve_wit_3_pure : swap_edge_partial_solve_wit_3_pure.
Axiom proof_of_swap_edge_partial_solve_wit_3 : swap_edge_partial_solve_wit_3.
Axiom proof_of_swap_edge_partial_solve_wit_4_pure : swap_edge_partial_solve_wit_4_pure.
Axiom proof_of_swap_edge_partial_solve_wit_4 : swap_edge_partial_solve_wit_4.
Axiom proof_of_swap_edge_partial_solve_wit_5_pure : swap_edge_partial_solve_wit_5_pure.
Axiom proof_of_swap_edge_partial_solve_wit_5 : swap_edge_partial_solve_wit_5.
Axiom proof_of_swap_edge_partial_solve_wit_6_pure : swap_edge_partial_solve_wit_6_pure.
Axiom proof_of_swap_edge_partial_solve_wit_6 : swap_edge_partial_solve_wit_6.
Axiom proof_of_partitionByWeight_safety_wit_1 : partitionByWeight_safety_wit_1.
Axiom proof_of_partitionByWeight_safety_wit_2 : partitionByWeight_safety_wit_2.
Axiom proof_of_partitionByWeight_safety_wit_3 : partitionByWeight_safety_wit_3.
Axiom proof_of_partitionByWeight_safety_wit_4 : partitionByWeight_safety_wit_4.
Axiom proof_of_partitionByWeight_safety_wit_5 : partitionByWeight_safety_wit_5.
Axiom proof_of_partitionByWeight_safety_wit_6 : partitionByWeight_safety_wit_6.
Axiom proof_of_partitionByWeight_entail_wit_1 : partitionByWeight_entail_wit_1.
Axiom proof_of_partitionByWeight_entail_wit_2_1 : partitionByWeight_entail_wit_2_1.
Axiom proof_of_partitionByWeight_entail_wit_2_2 : partitionByWeight_entail_wit_2_2.
Axiom proof_of_partitionByWeight_return_wit_1 : partitionByWeight_return_wit_1.
Axiom proof_of_partitionByWeight_partial_solve_wit_1 : partitionByWeight_partial_solve_wit_1.
Axiom proof_of_partitionByWeight_partial_solve_wit_2 : partitionByWeight_partial_solve_wit_2.
Axiom proof_of_partitionByWeight_partial_solve_wit_3_pure : partitionByWeight_partial_solve_wit_3_pure.
Axiom proof_of_partitionByWeight_partial_solve_wit_3 : partitionByWeight_partial_solve_wit_3.
Axiom proof_of_partitionByWeight_partial_solve_wit_4_pure : partitionByWeight_partial_solve_wit_4_pure.
Axiom proof_of_partitionByWeight_partial_solve_wit_4 : partitionByWeight_partial_solve_wit_4.
Axiom proof_of_quickByWeightRange_safety_wit_1 : quickByWeightRange_safety_wit_1.
Axiom proof_of_quickByWeightRange_safety_wit_2 : quickByWeightRange_safety_wit_2.
Axiom proof_of_quickByWeightRange_safety_wit_3 : quickByWeightRange_safety_wit_3.
Axiom proof_of_quickByWeightRange_safety_wit_4 : quickByWeightRange_safety_wit_4.
Axiom proof_of_quickByWeightRange_return_wit_1 : quickByWeightRange_return_wit_1.
Axiom proof_of_quickByWeightRange_return_wit_2 : quickByWeightRange_return_wit_2.
Axiom proof_of_quickByWeightRange_partial_solve_wit_1 : quickByWeightRange_partial_solve_wit_1.
Axiom proof_of_quickByWeightRange_partial_solve_wit_2 : quickByWeightRange_partial_solve_wit_2.
Axiom proof_of_quickByWeightRange_partial_solve_wit_3 : quickByWeightRange_partial_solve_wit_3.
Axiom proof_of_quickByWeight_safety_wit_1 : quickByWeight_safety_wit_1.
Axiom proof_of_quickByWeight_safety_wit_2 : quickByWeight_safety_wit_2.
Axiom proof_of_quickByWeight_safety_wit_3 : quickByWeight_safety_wit_3.
Axiom proof_of_quickByWeight_safety_wit_4 : quickByWeight_safety_wit_4.
Axiom proof_of_quickByWeight_return_wit_1 : quickByWeight_return_wit_1.
Axiom proof_of_quickByWeight_return_wit_2 : quickByWeight_return_wit_2.
Axiom proof_of_quickByWeight_partial_solve_wit_1 : quickByWeight_partial_solve_wit_1.
Axiom proof_of_kruskal_safety_wit_1 : kruskal_safety_wit_1.
Axiom proof_of_kruskal_safety_wit_2 : kruskal_safety_wit_2.
Axiom proof_of_kruskal_safety_wit_3 : kruskal_safety_wit_3.
Axiom proof_of_kruskal_safety_wit_4 : kruskal_safety_wit_4.
Axiom proof_of_kruskal_safety_wit_5 : kruskal_safety_wit_5.
Axiom proof_of_kruskal_safety_wit_6 : kruskal_safety_wit_6.
Axiom proof_of_kruskal_safety_wit_7 : kruskal_safety_wit_7.
Axiom proof_of_kruskal_safety_wit_8 : kruskal_safety_wit_8.
Axiom proof_of_kruskal_safety_wit_9 : kruskal_safety_wit_9.
Axiom proof_of_kruskal_safety_wit_10 : kruskal_safety_wit_10.
Axiom proof_of_kruskal_safety_wit_11 : kruskal_safety_wit_11.
Axiom proof_of_kruskal_safety_wit_12 : kruskal_safety_wit_12.
Axiom proof_of_kruskal_safety_wit_13 : kruskal_safety_wit_13.
Axiom proof_of_kruskal_safety_wit_14 : kruskal_safety_wit_14.
Axiom proof_of_kruskal_entail_wit_1 : kruskal_entail_wit_1.
Axiom proof_of_kruskal_entail_wit_2 : kruskal_entail_wit_2.
Axiom proof_of_kruskal_entail_wit_3 : kruskal_entail_wit_3.
Axiom proof_of_kruskal_entail_wit_4 : kruskal_entail_wit_4.
Axiom proof_of_kruskal_entail_wit_5_1 : kruskal_entail_wit_5_1.
Axiom proof_of_kruskal_entail_wit_5_2 : kruskal_entail_wit_5_2.
Axiom proof_of_kruskal_entail_wit_6 : kruskal_entail_wit_6.
Axiom proof_of_kruskal_return_wit_1 : kruskal_return_wit_1.
Axiom proof_of_kruskal_return_wit_2 : kruskal_return_wit_2.
Axiom proof_of_kruskal_partial_solve_wit_1 : kruskal_partial_solve_wit_1.
Axiom proof_of_kruskal_partial_solve_wit_2 : kruskal_partial_solve_wit_2.
Axiom proof_of_kruskal_partial_solve_wit_3 : kruskal_partial_solve_wit_3.
Axiom proof_of_kruskal_partial_solve_wit_4 : kruskal_partial_solve_wit_4.
Axiom proof_of_kruskal_partial_solve_wit_5 : kruskal_partial_solve_wit_5.
Axiom proof_of_kruskal_partial_solve_wit_6 : kruskal_partial_solve_wit_6.
Axiom proof_of_kruskal_partial_solve_wit_7 : kruskal_partial_solve_wit_7.
Axiom proof_of_kruskal_partial_solve_wit_8 : kruskal_partial_solve_wit_8.
Axiom proof_of_kruskal_partial_solve_wit_9_pure : kruskal_partial_solve_wit_9_pure.
Axiom proof_of_kruskal_partial_solve_wit_9 : kruskal_partial_solve_wit_9.
Axiom proof_of_kruskal_partial_solve_wit_10_pure : kruskal_partial_solve_wit_10_pure.
Axiom proof_of_kruskal_partial_solve_wit_10 : kruskal_partial_solve_wit_10.
Axiom proof_of_kruskal_partial_solve_wit_11 : kruskal_partial_solve_wit_11.
Axiom proof_of_kruskal_partial_solve_wit_12 : kruskal_partial_solve_wit_12.
Axiom proof_of_kruskal_partial_solve_wit_13 : kruskal_partial_solve_wit_13.
Axiom proof_of_kruskal_partial_solve_wit_14 : kruskal_partial_solve_wit_14.
Axiom proof_of_kruskal_partial_solve_wit_15 : kruskal_partial_solve_wit_15.
Axiom proof_of_kruskal_partial_solve_wit_16 : kruskal_partial_solve_wit_16.
Axiom proof_of_kruskal_partial_solve_wit_17 : kruskal_partial_solve_wit_17.
Axiom proof_of_kruskal_partial_solve_wit_18 : kruskal_partial_solve_wit_18.
Axiom proof_of_kruskal_low_level_spec_entail_high_level_spec : kruskal_low_level_spec_entail_high_level_spec.

End VC_Correct.
