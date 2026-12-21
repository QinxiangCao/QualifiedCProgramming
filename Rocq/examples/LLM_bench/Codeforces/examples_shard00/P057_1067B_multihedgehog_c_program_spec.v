From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P057_1067B_multihedgehog_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.
Module Export ProgramPredicates := P057_1067B_multihedgehog_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i64;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (nv: Z),
ALL (edges: (@list (Z * Z))),
ALL (eu_data: (@list Z)),
ALL (ev_data: (@list Z)),
ALL (n_before: Z),
ALL (head_before: Z),
ALL (to_before: Z),
ALL (next_before: Z),
ALL (deg_before: Z),
HoareFun ([i32; i64;  * i32;  * i32], i32)%ctype
  (fun '((_ as nn), ((_ as k), ((_ as eu), (_ as ev)))) =>
  (“ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (edges)) = (nv - 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv))) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (nn = nv) ”
  &&  “ (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 )))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> n_before)
  **  ((( &( "head" ) )) # Ptr  |-> head_before)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_before)))
  (fun '((_ as nn), ((_ as k), ((_ as eu), (_ as ev)))) retval =>
  (EX (head_after: Z)  (to_after: Z)  (next_after: Z)  (deg_after: Z) ,
  “ (Spec nv k edges retval ) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_after)
  **  ((( &( "to" ) )) # Ptr  |-> to_after)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_after)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_after)))
  F.
End WithCEnv.
End solver.
Module bfs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition bfs_run : naive_C_Rules.Spec ([i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (nv: Z),
ALL (edges: (@list (Z * Z))),
ALL (head_p: Z),
ALL (to_p: Z),
ALL (next_p: Z),
ALL (head_data: (@list Z)),
ALL (to_data: (@list Z)),
ALL (next_data: (@list Z)),
HoareFun ([i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as src), ((_ as parent), (_ as dist))) =>
  (“ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )))
  (fun '((_ as src), ((_ as parent), (_ as dist))) retval =>
  (EX (parent_data: (@list Z))  (dist_data: (@list Z)) ,
  “ (BFSResult nv edges src parent_data dist_data retval ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )))
  F.
End WithCEnv.
End bfs.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z)) ,
  “ (0 <= cap) ”
  &&  “ (((@Zlength Z) (values)) = cap) ”
  &&  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End WithCEnv.
End calloc.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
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
Definition malloc_shape : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full_shape retval cap )))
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
Module bfs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition bfs_run : Assertion :=
  func_ptr_spec ( &( "bfs" ) ) Specs.bfs.bfs_run.
End WithCEnv.
End bfs.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End WithCEnv.
End free.
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int.
End WithCEnv.
End calloc.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
Definition malloc_shape : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_shape.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
