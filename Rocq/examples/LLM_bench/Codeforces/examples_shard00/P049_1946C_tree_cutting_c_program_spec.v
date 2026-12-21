From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P049_1946C_tree_cutting_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.
Module Export ProgramPredicates := P049_1946C_tree_cutting_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (nv: Z),
ALL (kv: Z),
ALL (edges: (@list (Z * Z))),
ALL (eu_data: (@list Z)),
ALL (ev_data: (@list Z)),
ALL (n_before: Z),
ALL (k_before: Z),
ALL (head_before: Z),
ALL (to_before: Z),
ALL (next_before: Z),
ALL (parent_before: Z),
ALL (order_before: Z),
ALL (size_before: Z),
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as nn), ((_ as kk), ((_ as eu), (_ as ev)))) =>
  (“ (1 <= kv) ”
  &&  “ (kv < nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (((@Zlength (Z * Z)) (edges)) = (nv - 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ ((1 <= ((@snd Z Z) ((Znth i edges inhabitant)))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) ”
  &&  “ (Pre nv kv edges ) ”
  &&  “ (nn = nv) ”
  &&  “ (kk = kv) ”
  &&  “ (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 )))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> n_before)
  **  ((( &( "k" ) )) # Int  |-> k_before)
  **  ((( &( "head" ) )) # Ptr  |-> head_before)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "next_edge" ) )) # Ptr  |-> next_before)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_before)
  **  ((( &( "order" ) )) # Ptr  |-> order_before)
  **  ((( &( "size_sub" ) )) # Ptr  |-> size_before)))
  (fun '((_ as nn), ((_ as kk), ((_ as eu), (_ as ev)))) retval =>
  (EX (head_after: Z)  (to_after: Z)  (next_after: Z)  (parent_after: Z)  (order_after: Z)  (size_after: Z) ,
  “ (Spec nv kv edges retval ) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "k" ) )) # Int  |-> kv)
  **  ((( &( "head" ) )) # Ptr  |-> head_after)
  **  ((( &( "to" ) )) # Ptr  |-> to_after)
  **  ((( &( "next_edge" ) )) # Ptr  |-> next_after)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_after)
  **  ((( &( "order" ) )) # Ptr  |-> order_after)
  **  ((( &( "size_sub" ) )) # Ptr  |-> size_after)))
  F.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
ALL (nv: Z),
ALL (kv: Z),
ALL (edges: (@list (Z * Z))),
ALL (head_p: Z),
ALL (to_p: Z),
ALL (next_p: Z),
ALL (parent_p: Z),
ALL (order_p: Z),
ALL (size_p: Z),
ALL (head_data: (@list Z)),
ALL (to_data: (@list Z)),
ALL (next_data: (@list Z)),
ALL (parent_data: (@list Z)),
ALL (order_data: (@list Z)),
HoareFun ([i32], i32)%ctype
  (fun minimum =>
  (“ (1 <= minimum) ”
  &&  “ (minimum <= nv) ”
  &&  “ (1 <= kv) ”
  &&  “ (kv < nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (Pre nv kv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (RootedOrderModel nv edges parent_data order_data ) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (parent_data)) = nv) ”
  &&  “ (((@Zlength Z) (order_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_data)) = ((2 * nv ) - 2 )) ”
  &&  “ (((@Zlength Z) (next_data)) = ((2 * nv ) - 2 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nv)) -> ((((0 <= (Znth j order_data 0)) /\ ((Znth j order_data 0) < nv)) /\ ((-1) <= (Znth j parent_data 0))) /\ ((Znth j parent_data 0) < nv))) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "k" ) )) # Int  |-> kv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "next_edge" ) )) # Ptr  |-> next_p)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_p)
  **  ((( &( "order" ) )) # Ptr  |-> order_p)
  **  ((( &( "size_sub" ) )) # Ptr  |-> size_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full parent_p nv parent_data )
  **  (IntArray.full order_p nv order_data )
  **  (IntArray.undef_full size_p nv )))
  (fun minimum retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval <> 0) <-> (ThresholdFeasible nv kv edges minimum )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nv)) -> ((((0 <= (Znth j order_data 0)) /\ ((Znth j order_data 0) < nv)) /\ ((-1) <= (Znth j parent_data 0))) /\ ((Znth j parent_data 0) < nv))) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "k" ) )) # Int  |-> kv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "next_edge" ) )) # Ptr  |-> next_p)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_p)
  **  ((( &( "order" ) )) # Ptr  |-> order_p)
  **  ((( &( "size_sub" ) )) # Ptr  |-> size_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full parent_p nv parent_data )
  **  (IntArray.full order_p nv order_data )
  **  (IntArray.undef_full size_p nv )))
  F.
End WithCEnv.
End feasible.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_head : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  “ (((@Zlength Z) (values)) = cap) ”
  &&  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_to : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  “ (((@Zlength Z) (values)) = cap) ”
  &&  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_next_edge : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  “ (((@Zlength Z) (values)) = cap) ”
  &&  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_parent : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  “ (((@Zlength Z) (values)) = cap) ”
  &&  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_order : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  “ (((@Zlength Z) (values)) = cap) ”
  &&  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_size_sub : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  (IntArray.undef_full ptr cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_head : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_to : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_next_edge : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_parent : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_order : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_size_sub : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (EX (cells: (@list (@option Z))) ,
  “ (retval <> 0) ”
  &&  “ (FreshSizeCells cap cells ) ”
  &&  “ (((@Zlength (@option Z)) (cells)) = cap) ”
  &&  (IntArray.mixed_full retval cap cells )))
  F.
End WithCEnv.
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "feasible" ) ) Specs.feasible.default.
End WithCEnv.
End feasible.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_head : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_head.
Definition free_to : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_to.
Definition free_next_edge : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_next_edge.
Definition free_parent : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_parent.
Definition free_order : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_order.
Definition free_size_sub : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_size_sub.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_head : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_head.
Definition malloc_to : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_to.
Definition malloc_next_edge : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_next_edge.
Definition malloc_parent : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_parent.
Definition malloc_order : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_order.
Definition malloc_size_sub : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_size_sub.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
