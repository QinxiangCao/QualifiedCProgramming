From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.Kruskal Require Export kruskal_union_find_c_program.
Require Import SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_lib.
Local Open Scope monad.
Require Import ListLib.Base.Positional.
From SumLib Require Import ZRange.
Module Export ProgramPredicates := kruskal_union_find_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module kruskal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rw")) # Ptr  |-> retval_rw)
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
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )))
  F.
End WithCEnv.
End kruskal.
Module quickByWeight.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End quickByWeight.
Module quickByWeightRange.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End quickByWeightRange.
Module partitionByWeight.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End partitionByWeight.
Module swap_edge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End swap_edge.
Module swap_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End swap_int.
Module malloc_mst_tree.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "mst_tree")%ctype :=
  fun F =>
HoareFun ([],  * struct "mst_tree")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "ru")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rv")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rw")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_mst_tree.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (n > 0) ”
  &&  emp))
  (fun n retval =>
  ((IntArray.undef_full retval n )))
  F.
End WithCEnv.
End malloc_int_array.
Module uf_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_free.default.
End WithCEnv.
End uf_free.
Module uf_connected.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32; i32], i32)%ctype := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_connected.default.
End WithCEnv.
End uf_connected.
Module uf_union.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32; i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_union.default.
End WithCEnv.
End uf_union.
Module uf_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "union_find"; i32], i32)%ctype := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_find.default.
End WithCEnv.
End uf_find.
Module uf_create.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "union_find")%ctype := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_create.default.
End WithCEnv.
End uf_create.
End Specs.

Module FnPtrSpec.
Module kruskal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "kruskal" ) ) Specs.kruskal.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "kruskal" ) ) Specs.kruskal.high_level_spec.
End WithCEnv.
End kruskal.
Module quickByWeight.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quickByWeight" ) ) Specs.quickByWeight.default.
End WithCEnv.
End quickByWeight.
Module quickByWeightRange.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quickByWeightRange" ) ) Specs.quickByWeightRange.default.
End WithCEnv.
End quickByWeightRange.
Module partitionByWeight.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "partitionByWeight" ) ) Specs.partitionByWeight.default.
End WithCEnv.
End partitionByWeight.
Module swap_edge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_edge" ) ) Specs.swap_edge.default.
End WithCEnv.
End swap_edge.
Module swap_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "swap_int" ) ) Specs.swap_int.neq.
End WithCEnv.
End swap_int.
Module malloc_mst_tree.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mst_tree" ) ) Specs.malloc_mst_tree.default.
End WithCEnv.
End malloc_mst_tree.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End WithCEnv.
End malloc_int_array.
Module uf_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.FnPtrSpec.uf_free.default.
End WithCEnv.
End uf_free.
Module uf_connected.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.FnPtrSpec.uf_connected.default.
End WithCEnv.
End uf_connected.
Module uf_union.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.FnPtrSpec.uf_union.default.
End WithCEnv.
End uf_union.
Module uf_find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.FnPtrSpec.uf_find.default.
End WithCEnv.
End uf_find.
Module uf_create.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.FnPtrSpec.uf_create.default.
End WithCEnv.
End uf_create.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv kruskal_union_find_c_program.ProgramArch.pointer_model}.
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
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rw")) # Ptr  |-> retval_rw)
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
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "ru")) # Ptr  |-> retval_ru)
  **  (IntArray.full retval_ru (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rv")) # Ptr  |-> retval_rv)
  **  (IntArray.full retval_rv (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "rw")) # Ptr  |-> retval_rw)
  **  (IntArray.full retval_rw (n - 1 ) lrw )))
  F.

End NamedFunctionSpecs.
