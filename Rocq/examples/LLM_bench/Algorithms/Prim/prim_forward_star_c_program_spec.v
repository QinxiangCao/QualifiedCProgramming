From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Export prim_forward_star_c_program.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.
Require Import ListLib.Base.Positional.
Module Export ProgramPredicates := prim_forward_star_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module prim.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv prim_forward_star_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ ((2 * m ) < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (retval <> 0) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ ((2 * m ) < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )))
  F.
End WithCEnv.
End prim.
Module malloc_mst_tree.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv prim_forward_star_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "mst_tree")%ctype :=
  fun F =>
HoareFun ([],  * struct "mst_tree")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "u")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "v")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "wt")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_mst_tree.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv prim_forward_star_c_program.ProgramArch.pointer_model}.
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
End Specs.

Module FnPtrSpec.
Module prim.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv prim_forward_star_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "prim" ) ) Specs.prim.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "prim" ) ) Specs.prim.high_level_spec.
End WithCEnv.
End prim.
Module malloc_mst_tree.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv prim_forward_star_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mst_tree" ) ) Specs.malloc_mst_tree.default.
End WithCEnv.
End malloc_mst_tree.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv prim_forward_star_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End WithCEnv.
End malloc_int_array.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutmst_tree : @RecordLayoutmst_tree CEnv prim_forward_star_c_program.ProgramArch.pointer_model}.
Definition prim_sig : FuncSig := ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype.

Definition prim_low_level_spec : naive_C_Rules.Spec prim_sig :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ ((2 * m ) < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (retval <> 0) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )))
  F.

Definition prim_high_level_spec : naive_C_Rules.Spec prim_sig :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ ((2 * m ) < INT_MAX) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&(((RE_const (retval) (FET_struct "mst_tree"))) ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )))
  F.

End NamedFunctionSpecs.
