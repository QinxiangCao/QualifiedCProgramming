From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.
Local Open Scope sac.

Module Specs.
Module solver.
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
End solver.
Module bfs.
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
End bfs.
Module free.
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
End free.
Module calloc.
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
End calloc.
Module malloc.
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
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module bfs.
Definition bfs_run : Assertion :=
  func_ptr_spec ( &( "bfs" ) ) Specs.bfs.bfs_run.
End bfs.
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End free.
Module calloc.
Definition calloc_int : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int.
End calloc.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
Definition malloc_shape : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_shape.
End malloc.
End FnPtrSpec.

(*----- Function bfs -----*)

Definition bfs_safety_wit_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval nv )
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_safety_wit_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "l" ) )) # Int  |->_)
  **  (IntArray.undef_full retval nv )
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_safety_wit_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (((retval + (0 * sizeof(INT)))) # Int  |-> src)
  **  (IntArray.undef_seg retval 1 nv )
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "l" ) )) # Int  |-> 0)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition bfs_safety_wit_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (((retval + (0 * sizeof(INT)))) # Int  |-> src)
  **  (IntArray.undef_seg retval 1 nv )
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "l" ) )) # Int  |-> 0)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_safety_wit_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "i" ) )) # Int  |->_)
  **  (((retval + (0 * sizeof(INT)))) # Int  |-> src)
  **  (IntArray.undef_seg retval 1 nv )
  **  ((( &( "r" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "l" ) )) # Int  |-> 0)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_safety_wit_6 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition bfs_safety_wit_7 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_safety_wit_8 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (IntArray.full dist nv ((@replace_Znth Z) (i) ((-1)) (dist_data)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition bfs_safety_wit_9 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (IntArray.full dist nv ((@replace_Znth Z) (i) ((-1)) (dist_data)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_safety_wit_10 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (IntArray.full parent nv ((@replace_Znth Z) (i) ((-1)) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) (i) ((-1)) (dist_data)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition bfs_safety_wit_11 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (IntArray.full parent nv ((@replace_Znth Z) (i) ((-1)) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) (i) ((-1)) (dist_data)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_safety_wit_12 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_safety_wit_13 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.seg q 0 r queue_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth (l - 0 ) queue_data 0))
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ ((l + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (l + 1 )) ”
.

Definition bfs_safety_wit_14 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.seg q 0 r queue_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth (l - 0 ) queue_data 0))
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_safety_wit_15 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (GraphPre nv edges )) (PreH4 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH5 : (0 < l)) (PreH6 : (l <= r)) (PreH7 : (r = ((@Zlength Z) (queue_data)))) (PreH8 : (r <= nv)) (PreH9 : (0 <= v)) (PreH10 : (v < nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv ) - 2 ))) (PreH15 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH16 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH17 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition bfs_safety_wit_16 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (GraphPre nv edges )) (PreH4 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH5 : (0 < l)) (PreH6 : (l <= r)) (PreH7 : (r = ((@Zlength Z) (queue_data)))) (PreH8 : (r <= nv)) (PreH9 : (0 <= v)) (PreH10 : (v < nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : ((-1) <= e)) (PreH14 : (e < ((2 * nv ) - 2 ))) (PreH15 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH16 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH17 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_safety_wit_17 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : (e <> (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= v)) (PreH11 : (v < nv)) (PreH12 : (0 <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv ) - 2 ))) (PreH16 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH17 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bfs_safety_wit_18 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (((Znth v dist_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth v dist_data 0) + 1 )) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (((Znth v dist_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth v dist_data 0) + 1 )) ”
).

Definition bfs_safety_wit_18_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (((Znth v dist_data 0) + 1 ) <= INT_MAX) ”
.

Definition bfs_safety_wit_18_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((INT_MIN) <= ((Znth v dist_data 0) + 1 )) ”
.

Definition bfs_safety_wit_19 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_safety_wit_20 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.seg q 0 (r + 1 ) ((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg q (r + 1 ) nv )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition bfs_safety_wit_21 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.seg q 0 (r + 1 ) ((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg q (r + 1 ) nv )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "src" ) )) # Int  |-> src)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "far" ) )) # Int  |-> far)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bfs_entail_wit_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (((retval + (0 * sizeof(INT)))) # Int  |-> src)
  **  (IntArray.undef_seg retval 1 nv )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  EX (parent_data: (@list Z))  (dist_data: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 = 0) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (parent_data)) = nv) ”
  &&  “ (((@Zlength Z) (dist_data)) = nv) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> ((Znth j parent_data 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> ((Znth j dist_data 0) = (-1))) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg retval 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg retval 1 nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (src <= INT_MAX)) (PreH2 : (src >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (0 <= src)) (PreH7 : (src < nv)) (PreH8 : (GraphPre nv edges )) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )),
  (((retval + (0 * sizeof(INT)))) # Int  |-> src)
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  EX (parent_data: (@list Z))  (dist_data: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ ((0 + 1 ) = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (parent_data)) = nv) ”
  &&  “ (((@Zlength Z) (dist_data)) = nv) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> ((Znth j parent_data 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> ((Znth j dist_data 0) = (-1))) ”
  &&  (IntArray.seg retval 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
).

Definition bfs_entail_wit_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (IntArray.full parent nv ((@replace_Znth Z) (i) ((-1)) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) (i) ((-1)) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
|--
  EX (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (l = 0) ”
  &&  “ (r = 1) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nv) ”
  &&  “ (((@Zlength Z) (parent_data_2)) = nv) ”
  &&  “ (((@Zlength Z) (dist_data_2)) = nv) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j parent_data_2 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j dist_data_2 0) = (-1))) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j ((@replace_Znth Z) (i) ((-1)) (dist_data)) 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j ((@replace_Znth Z) (i) ((-1)) (parent_data)) 0) = (-1))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) ((-1)) (dist_data)))) = nv) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) ((-1)) (parent_data)))) = nv) ”
  &&  emp
).

Definition bfs_entail_wit_2_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j ((@replace_Znth Z) (i) ((-1)) (dist_data)) 0) = (-1)))
.

Definition bfs_entail_wit_2_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j ((@replace_Znth Z) (i) ((-1)) (parent_data)) 0) = (-1)))
.

Definition bfs_entail_wit_2_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (((@Zlength Z) (((@replace_Znth Z) (i) ((-1)) (dist_data)))) = nv)
.

Definition bfs_entail_wit_2_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (((@Zlength Z) (((@replace_Znth Z) (i) ((-1)) (parent_data)))) = nv)
.

Definition bfs_entail_wit_3 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (IntArray.full dist nv ((@replace_Znth Z) (src) (0) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
|--
  EX (queue_data: (@list Z))  (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv))) ”
  &&  “ (BFSQueueState nv edges src l src queue_data parent_data_2 dist_data_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  TT && emp 
|--
  “ (BFSQueueState nv edges src 0 src ((@cons Z) (src) ((@nil Z))) parent_data ((@replace_Znth Z) (src) (0) (dist_data)) ) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < 1)) -> ((0 <= (Znth qindex ((@cons Z) (src) ((@nil Z))) 0)) /\ ((Znth qindex ((@cons Z) (src) ((@nil Z))) 0) < ((@Zlength Z) (parent_data))))) ”
  &&  “ (1 = ((@Zlength Z) (((@cons Z) (src) ((@nil Z)))))) ”
  &&  emp
).

Definition bfs_entail_wit_3_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (BFSQueueState nv edges src 0 src ((@cons Z) (src) ((@nil Z))) parent_data ((@replace_Znth Z) (src) (0) (dist_data)) )
.

Definition bfs_entail_wit_3_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  forall (qindex : Z), (((0 <= qindex) /\ (qindex < 1)) -> ((0 <= (Znth qindex ((@cons Z) (src) ((@nil Z))) 0)) /\ ((Znth qindex ((@cons Z) (src) ((@nil Z))) 0) < ((@Zlength Z) (parent_data)))))
.

Definition bfs_entail_wit_3_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z)  (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (1 = ((@Zlength Z) (((@cons Z) (src) ((@nil Z))))))
.

Definition bfs_entail_wit_4_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.full head_p nv head_data )
  **  (IntArray.full dist nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  EX (queue_data_2: (@list Z))  (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < (l + 1 )) ”
  &&  “ ((l + 1 ) <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data_2))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= (Znth (l - 0 ) queue_data 0)) ”
  &&  “ ((Znth (l - 0 ) queue_data 0) < nv) ”
  &&  “ (0 <= (Znth (l - 0 ) queue_data 0)) ”
  &&  “ ((Znth (l - 0 ) queue_data 0) < nv) ”
  &&  “ ((-1) <= (Znth (Znth (l - 0 ) queue_data 0) head_data 0)) ”
  &&  “ ((Znth (Znth (l - 0 ) queue_data 0) head_data 0) < ((2 * nv ) - 2 )) ”
  &&  “ (((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) -> ((((0 <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0)) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0))) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ ((((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) dist_data_2 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src (l + 1 ) (Znth (l - 0 ) queue_data 0) queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data (Znth (l - 0 ) queue_data 0) (Znth (Znth (l - 0 ) queue_data 0) head_data 0) ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data_2 )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  TT && emp 
|--
  “ (BFSAdjState nv edges src (l + 1 ) (Znth (l - 0 ) queue_data 0) queue_data parent_data dist_data head_data to_data next_data (Znth (l - 0 ) queue_data 0) (Znth (Znth (l - 0 ) queue_data 0) head_data 0) ) ”
  &&  “ ((((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) -> ((((0 <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0)) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0))) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ ((Znth (Znth (l - 0 ) queue_data 0) head_data 0) < ((2 * nv ) - 2 )) ”
  &&  “ ((-1) <= (Znth (Znth (l - 0 ) queue_data 0) head_data 0)) ”
  &&  emp
).

Definition bfs_entail_wit_4_1_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (BFSAdjState nv edges src (l + 1 ) (Znth (l - 0 ) queue_data 0) queue_data parent_data dist_data head_data to_data next_data (Znth (l - 0 ) queue_data 0) (Znth (Znth (l - 0 ) queue_data 0) head_data 0) )
.

Definition bfs_entail_wit_4_1_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) dist_data 0) < 0)) -> (r < nv))
.

Definition bfs_entail_wit_4_1_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) -> ((((0 <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0)) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0))) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0) < ((2 * nv ) - 2 ))))
.

Definition bfs_entail_wit_4_1_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((Znth (Znth (l - 0 ) queue_data 0) head_data 0) < ((2 * nv ) - 2 ))
.

Definition bfs_entail_wit_4_1_split_goal_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((-1) <= (Znth (Znth (l - 0 ) queue_data 0) head_data 0))
.

Definition bfs_entail_wit_4_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.full head_p nv head_data )
  **  (IntArray.full dist nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  EX (queue_data_2: (@list Z))  (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < (l + 1 )) ”
  &&  “ ((l + 1 ) <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data_2))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= (Znth (l - 0 ) queue_data 0)) ”
  &&  “ ((Znth (l - 0 ) queue_data 0) < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= (Znth (Znth (l - 0 ) queue_data 0) head_data 0)) ”
  &&  “ ((Znth (Znth (l - 0 ) queue_data 0) head_data 0) < ((2 * nv ) - 2 )) ”
  &&  “ (((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) -> ((((0 <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0)) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0))) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ ((((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) dist_data_2 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src (l + 1 ) far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data (Znth (l - 0 ) queue_data 0) (Znth (Znth (l - 0 ) queue_data 0) head_data 0) ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data_2 )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  TT && emp 
|--
  “ (BFSAdjState nv edges src (l + 1 ) far queue_data parent_data dist_data head_data to_data next_data (Znth (l - 0 ) queue_data 0) (Znth (Znth (l - 0 ) queue_data 0) head_data 0) ) ”
  &&  “ ((((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) -> ((((0 <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0)) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0))) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ ((Znth (Znth (l - 0 ) queue_data 0) head_data 0) < ((2 * nv ) - 2 )) ”
  &&  “ ((-1) <= (Znth (Znth (l - 0 ) queue_data 0) head_data 0)) ”
  &&  emp
).

Definition bfs_entail_wit_4_2_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (BFSAdjState nv edges src (l + 1 ) far queue_data parent_data dist_data head_data to_data next_data (Znth (l - 0 ) queue_data 0) (Znth (Znth (l - 0 ) queue_data 0) head_data 0) )
.

Definition bfs_entail_wit_4_2_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) dist_data 0) < 0)) -> (r < nv))
.

Definition bfs_entail_wit_4_2_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (((Znth (Znth (l - 0 ) queue_data 0) head_data 0) <> (-1)) -> ((((0 <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0)) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0))) /\ ((Znth (Znth (Znth (l - 0 ) queue_data 0) head_data 0) next_data 0) < ((2 * nv ) - 2 ))))
.

Definition bfs_entail_wit_4_2_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((Znth (Znth (l - 0 ) queue_data 0) head_data 0) < ((2 * nv ) - 2 ))
.

Definition bfs_entail_wit_4_2_split_goal_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((-1) <= (Znth (Znth (l - 0 ) queue_data 0) head_data 0))
.

Definition bfs_entail_wit_5_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 (r + 1 ) ((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg q (r + 1 ) nv )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
|--
  EX (queue_data_2: (@list Z))  (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= (r + 1 )) ”
  &&  “ ((r + 1 ) = ((@Zlength Z) (queue_data_2))) ”
  &&  “ ((r + 1 ) <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= (Znth e next_data 0)) ”
  &&  “ ((Znth e next_data 0) < ((2 * nv ) - 2 )) ”
  &&  “ (((Znth e next_data 0) <> (-1)) -> ((((0 <= (Znth (Znth e next_data 0) to_data 0)) /\ ((Znth (Znth e next_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth e next_data 0) next_data 0))) /\ ((Znth (Znth e next_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ ((((Znth e next_data 0) <> (-1)) /\ ((Znth (Znth (Znth e next_data 0) to_data 0) dist_data_2 0) < 0)) -> ((r + 1 ) < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data v (Znth e next_data 0) ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 (r + 1 ) queue_data_2 )
  **  (IntArray.undef_seg q (r + 1 ) nv )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  TT && emp 
|--
  “ (BFSAdjState nv edges src l far ((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) head_data to_data next_data v (Znth e next_data 0) ) ”
  &&  “ ((((Znth e next_data 0) <> (-1)) /\ ((Znth (Znth (Znth e next_data 0) to_data 0) ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) 0) < 0)) -> ((r + 1 ) < nv)) ”
  &&  “ (((Znth e next_data 0) <> (-1)) -> ((((0 <= (Znth (Znth e next_data 0) to_data 0)) /\ ((Znth (Znth e next_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth e next_data 0) next_data 0))) /\ ((Znth (Znth e next_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ ((r + 1 ) = ((@Zlength Z) (((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition bfs_entail_wit_5_1_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (BFSAdjState nv edges src l far ((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))) ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) head_data to_data next_data v (Znth e next_data 0) )
.

Definition bfs_entail_wit_5_1_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  ((((Znth e next_data 0) <> (-1)) /\ ((Znth (Znth (Znth e next_data 0) to_data 0) ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) 0) < 0)) -> ((r + 1 ) < nv))
.

Definition bfs_entail_wit_5_1_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (((Znth e next_data 0) <> (-1)) -> ((((0 <= (Znth (Znth e next_data 0) to_data 0)) /\ ((Znth (Znth e next_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth e next_data 0) next_data 0))) /\ ((Znth (Znth e next_data 0) next_data 0) < ((2 * nv ) - 2 ))))
.

Definition bfs_entail_wit_5_1_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  ((r + 1 ) = ((@Zlength Z) (((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))))))
.

Definition bfs_entail_wit_5_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  EX (queue_data_2: (@list Z))  (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data_2))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= (Znth e next_data 0)) ”
  &&  “ ((Znth e next_data 0) < ((2 * nv ) - 2 )) ”
  &&  “ (((Znth e next_data 0) <> (-1)) -> ((((0 <= (Znth (Znth e next_data 0) to_data 0)) /\ ((Znth (Znth e next_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth e next_data 0) next_data 0))) /\ ((Znth (Znth e next_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ ((((Znth e next_data 0) <> (-1)) /\ ((Znth (Znth (Znth e next_data 0) to_data 0) dist_data_2 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data v (Znth e next_data 0) ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data_2 )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  TT && emp 
|--
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v (Znth e next_data 0) ) ”
  &&  “ ((((Znth e next_data 0) <> (-1)) /\ ((Znth (Znth (Znth e next_data 0) to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (((Znth e next_data 0) <> (-1)) -> ((((0 <= (Znth (Znth e next_data 0) to_data 0)) /\ ((Znth (Znth e next_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth e next_data 0) next_data 0))) /\ ((Znth (Znth e next_data 0) next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  emp
).

Definition bfs_entail_wit_5_2_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v (Znth e next_data 0) )
.

Definition bfs_entail_wit_5_2_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  ((((Znth e next_data 0) <> (-1)) /\ ((Znth (Znth (Znth e next_data 0) to_data 0) dist_data 0) < 0)) -> (r < nv))
.

Definition bfs_entail_wit_5_2_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (((Znth e next_data 0) <> (-1)) -> ((((0 <= (Znth (Znth e next_data 0) to_data 0)) /\ ((Znth (Znth e next_data 0) to_data 0) < nv)) /\ ((-1) <= (Znth (Znth e next_data 0) next_data 0))) /\ ((Znth (Znth e next_data 0) next_data 0) < ((2 * nv ) - 2 ))))
.

Definition bfs_entail_wit_6 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= v)) (PreH11 : (v < nv)) (PreH12 : (0 <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv ) - 2 ))) (PreH16 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH17 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  EX (queue_data_2: (@list Z))  (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data_2))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data_2 0)) /\ ((Znth qindex queue_data_2 0) < nv))) ”
  &&  “ (BFSQueueState nv edges src l far queue_data_2 parent_data_2 dist_data_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data_2 )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= v)) (PreH11 : (v < nv)) (PreH12 : (0 <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv ) - 2 ))) (PreH16 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH17 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  TT && emp 
|--
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data ) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv))) ”
  &&  emp
).

Definition bfs_entail_wit_6_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= v)) (PreH11 : (v < nv)) (PreH12 : (0 <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv ) - 2 ))) (PreH16 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH17 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (BFSQueueState nv edges src l far queue_data parent_data dist_data )
.

Definition bfs_entail_wit_6_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z)  (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= v)) (PreH11 : (v < nv)) (PreH12 : (0 <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv ) - 2 ))) (PreH16 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH17 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))
.

Definition bfs_entail_wit_7 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : (l >= r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  EX (queue_data_2: (@list Z))  (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (((@Zlength Z) (queue_data_2)) = nv) ”
  &&  “ (BFSResult nv edges src parent_data_2 dist_data_2 far ) ”
  &&  ((( &( "l" ) )) # Int  |-> nv)
  **  ((( &( "r" ) )) # Int  |-> nv)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full q nv queue_data_2 )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : (l >= r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
|--
  EX (queue_data_2: (@list Z)) ,
  “ (r = nv) ”
  &&  “ (l = nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (((@Zlength Z) (queue_data_2)) = nv) ”
  &&  “ (BFSResult nv edges src parent_data dist_data far ) ”
  &&  (IntArray.full q nv queue_data_2 )
).

Definition bfs_return_wit_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (far: Z)  (PreH1 : (1 <= nv)) (PreH2 : (((@Zlength Z) (queue_data)) = nv)) (PreH3 : (BFSResult nv edges src parent_data dist_data far )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  EX (parent_data_2: (@list Z))  (dist_data_2: (@list Z)) ,
  “ (BFSResult nv edges src parent_data_2 dist_data_2 far ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full parent nv parent_data_2 )
  **  (IntArray.full dist nv dist_data_2 )
.

Definition bfs_partial_solve_wit_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z)  (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (0 <= src)) (PreH4 : (src < nv)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  “ (0 <= nv) ”
  &&  “ ((nv * sizeof(INT) ) = (nv * sizeof(INT) )) ”
  &&  “ (1 <= nv) ”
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
  **  (IntArray.full_shape dist nv )
.

Definition bfs_partial_solve_wit_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.undef_full retval nv )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
|--
  “ (retval <> 0) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg retval 1 nv )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape parent nv )
  **  (IntArray.full_shape dist nv )
.

Definition bfs_partial_solve_wit_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (i < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (l = 0) ”
  &&  “ (r = 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nv) ”
  &&  “ (((@Zlength Z) (parent_data)) = nv) ”
  &&  “ (((@Zlength Z) (dist_data)) = nv) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1))) ”
  &&  (((dist + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist i 0 nv dist_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  (IntArray.full dist nv ((@replace_Znth Z) (i) ((-1)) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (i < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (l = 0) ”
  &&  “ (r = 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nv) ”
  &&  “ (((@Zlength Z) (parent_data)) = nv) ”
  &&  “ (((@Zlength Z) (dist_data)) = nv) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1))) ”
  &&  (((parent + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent i 0 nv parent_data )
  **  (IntArray.full dist nv ((@replace_Znth Z) (i) ((-1)) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
.

Definition bfs_partial_solve_wit_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (i: Z) (q: Z)  (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (0 <= src)) (PreH5 : (src < nv)) (PreH6 : (GraphPre nv edges )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (l = 0)) (PreH9 : (r = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Z) (parent_data)) = nv)) (PreH13 : (((@Zlength Z) (dist_data)) = nv)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1)))),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (i >= nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= src) ”
  &&  “ (src < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (l = 0) ”
  &&  “ (r = 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nv) ”
  &&  “ (((@Zlength Z) (parent_data)) = nv) ”
  &&  “ (((@Zlength Z) (dist_data)) = nv) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j parent_data 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j dist_data 0) = (-1))) ”
  &&  (((dist + (src * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist src 0 nv dist_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 1 ((@cons Z) (src) ((@nil Z))) )
  **  (IntArray.undef_seg q 1 nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_6 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (l < r) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv))) ”
  &&  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data ) ”
  &&  (((q + (l * sizeof(INT)))) # Int  |-> (Znth (l - 0 ) queue_data 0))
  **  (IntArray.missing_i q l 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
.

Definition bfs_partial_solve_wit_7 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (l < r) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv))) ”
  &&  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data ) ”
  &&  (((dist + ((Znth (l - 0 ) queue_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (l - 0 ) queue_data 0) dist_data 0))
  **  (IntArray.missing_i dist (Znth (l - 0 ) queue_data 0) 0 nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_8 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : (l < r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= far)) (PreH11 : (far < nv)) (PreH12 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ (l < r) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv))) ”
  &&  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data ) ”
  &&  (((dist + (far * sizeof(INT)))) # Int  |-> (Znth far dist_data 0))
  **  (IntArray.missing_i dist far 0 nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_9 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) > (Znth far dist_data 0)) ”
  &&  “ (l < r) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv))) ”
  &&  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data ) ”
  &&  (((head_p + ((Znth (l - 0 ) queue_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (l - 0 ) queue_data 0) head_data 0))
  **  (IntArray.missing_i head_p (Znth (l - 0 ) queue_data 0) 0 nv head_data )
  **  (IntArray.full dist nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_10 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (far: Z) (q: Z)  (PreH1 : ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0))) (PreH2 : (l < r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= far)) (PreH12 : (far < nv)) (PreH13 : forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth (l - 0 ) queue_data 0) dist_data 0) <= (Znth far dist_data 0)) ”
  &&  “ (l < r) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ forall (qindex : Z), (((0 <= qindex) /\ (qindex < r)) -> ((0 <= (Znth qindex queue_data 0)) /\ ((Znth qindex queue_data 0) < nv))) ”
  &&  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data ) ”
  &&  (((head_p + ((Znth (l - 0 ) queue_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (l - 0 ) queue_data 0) head_data 0))
  **  (IntArray.missing_i head_p (Znth (l - 0 ) queue_data 0) 0 nv head_data )
  **  (IntArray.full dist nv dist_data )
  **  (IntArray.seg q 0 r queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_11 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : (e <> (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= v)) (PreH11 : (v < nv)) (PreH12 : (0 <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv ) - 2 ))) (PreH16 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH17 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int  |-> (Znth e to_data 0))
  **  (IntArray.missing_i to_p e 0 ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
.

Definition bfs_partial_solve_wit_12 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : (e <> (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (0 < l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Z) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : (0 <= v)) (PreH11 : (v < nv)) (PreH12 : (0 <= far)) (PreH13 : (far < nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e < ((2 * nv ) - 2 ))) (PreH16 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH17 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((dist + ((Znth e to_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth e to_data 0) dist_data 0))
  **  (IntArray.missing_i dist (Znth e to_data 0) 0 nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_13 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int  |-> (Znth e to_data 0))
  **  (IntArray.missing_i to_p e 0 ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full dist nv dist_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_14 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full dist nv dist_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((dist + (v * sizeof(INT)))) # Int  |-> (Znth v dist_data 0))
  **  (IntArray.missing_i dist v 0 nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_15 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((dist + ((Znth e to_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist (Znth e to_data 0) 0 nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_16 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int  |-> (Znth e to_data 0))
  **  (IntArray.missing_i to_p e 0 ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_17 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((parent + ((Znth e to_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent (Znth e to_data 0) 0 nv parent_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
.

Definition bfs_partial_solve_wit_18 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((to_p + (e * sizeof(INT)))) # Int  |-> (Znth e to_data 0))
  **  (IntArray.missing_i to_p e 0 ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
.

Definition bfs_partial_solve_wit_19 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((q + (r * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg q (r + 1 ) nv )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
.

Definition bfs_partial_solve_wit_20 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.seg q 0 (r + 1 ) ((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg q (r + 1 ) nv )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((next_p + (e * sizeof(INT)))) # Int  |-> (Znth e next_data 0))
  **  (IntArray.missing_i next_p e 0 ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 (r + 1 ) ((@app Z) (queue_data) (((@cons Z) ((Znth e to_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg q (r + 1 ) nv )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full parent nv ((@replace_Znth Z) ((Znth e to_data 0)) (v) (parent_data)) )
  **  (IntArray.full dist nv ((@replace_Znth Z) ((Znth e to_data 0)) (((Znth v dist_data 0) + 1 )) (dist_data)) )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
.

Definition bfs_partial_solve_wit_21 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (l: Z) (r: Z) (v: Z) (far: Z) (e: Z) (q: Z)  (PreH1 : ((Znth (Znth e to_data 0) dist_data 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (0 < l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Z) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : (0 <= v)) (PreH12 : (v < nv)) (PreH13 : (0 <= far)) (PreH14 : (far < nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e < ((2 * nv ) - 2 ))) (PreH17 : ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 ))))) (PreH18 : (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e )),
  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
|--
  “ ((Znth (Znth e to_data 0) dist_data 0) >= 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (0 < l) ”
  &&  “ (l <= r) ”
  &&  “ (r = ((@Zlength Z) (queue_data))) ”
  &&  “ (r <= nv) ”
  &&  “ (0 <= v) ”
  &&  “ (v < nv) ”
  &&  “ (0 <= far) ”
  &&  “ (far < nv) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < ((2 * nv ) - 2 )) ”
  &&  “ ((e <> (-1)) -> ((((0 <= (Znth e to_data 0)) /\ ((Znth e to_data 0) < nv)) /\ ((-1) <= (Znth e next_data 0))) /\ ((Znth e next_data 0) < ((2 * nv ) - 2 )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e to_data 0) dist_data 0) < 0)) -> (r < nv)) ”
  &&  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e ) ”
  &&  (((next_p + (e * sizeof(INT)))) # Int  |-> (Znth e next_data 0))
  **  (IntArray.missing_i next_p e 0 ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full dist nv dist_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg q 0 r queue_data )
  **  (IntArray.undef_seg q r nv )
  **  (IntArray.full parent nv parent_data )
.

Definition bfs_partial_solve_wit_22 :=
forall (nv: Z) (edges: (@list (Z * Z))) (head_p: Z) (to_p: Z) (next_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (src: Z) (parent: Z) (dist: Z) (queue_data: (@list Z)) (parent_data: (@list Z)) (dist_data: (@list Z)) (far: Z) (q: Z)  (PreH1 : (1 <= nv)) (PreH2 : (((@Zlength Z) (queue_data)) = nv)) (PreH3 : (BFSResult nv edges src parent_data dist_data far )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full q nv queue_data )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (queue_data)) = nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (((@Zlength Z) (queue_data)) = nv) ”
  &&  “ (BFSResult nv edges src parent_data dist_data far ) ”
  &&  (IntArray.full q nv queue_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full parent nv parent_data )
  **  (IntArray.full dist nv dist_data )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (to_before: Z) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH9 : (Pre nv k edges )) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH12 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (((2 * nn ) - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * nn ) - 2 )) ”
.

Definition solver_safety_wit_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (to_before: Z) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH9 : (Pre nv k edges )) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH12 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ ((2 * nn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * nn )) ”
.

Definition solver_safety_wit_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (to_before: Z) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH9 : (Pre nv k edges )) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH12 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (to_before: Z) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH9 : (Pre nv k edges )) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH12 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH10 : (Pre nv k edges )) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (((2 * nn ) - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * nn ) - 2 )) ”
.

Definition solver_safety_wit_6 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH10 : (Pre nv k edges )) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ ((2 * nn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * nn )) ”
.

Definition solver_safety_wit_7 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH10 : (Pre nv k edges )) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_8 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH10 : (Pre nv k edges )) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_4 ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> retval_4)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.seg head_p 0 (i + 1 ) ((@app Z) (head_init) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg head_p (i + 1 ) nv )
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.seg head_p 0 (i + 1 ) ((@app Z) (head_init) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg head_p (i + 1 ) nv )
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 i head_init )
  **  (IntArray.undef_seg head_p i nv )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_13 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 i head_init )
  **  (IntArray.undef_seg head_p i nv )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  ((( &( "ec" ) )) # Int  |->_)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 i head_init )
  **  (IntArray.undef_seg head_p i nv )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ec" ) )) # Int  |-> 0)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 i head_init )
  **  (IntArray.undef_seg head_p i nv )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre nv k edges )) (PreH6 : (0 <= i)) (PreH7 : (i <= (nv - 1 ))) (PreH8 : (ec = (2 * i ))) (PreH9 : (((@Zlength Z) (head_data)) = nv)) (PreH10 : (((@Zlength Z) (to_done)) = ec)) (PreH11 : (((@Zlength Z) (next_done)) = ec)) (PreH12 : (((@Zlength Z) (degree_data)) = nv)) (PreH13 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH14 : (DegreePrefix nv edges i degree_data )) (PreH15 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre nv k edges )) (PreH6 : (0 <= i)) (PreH7 : (i <= (nv - 1 ))) (PreH8 : (ec = (2 * i ))) (PreH9 : (((@Zlength Z) (head_data)) = nv)) (PreH10 : (((@Zlength Z) (to_done)) = ec)) (PreH11 : (((@Zlength Z) (next_done)) = ec)) (PreH12 : (((@Zlength Z) (degree_data)) = nv)) (PreH13 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH14 : (DegreePrefix nv edges i degree_data )) (PreH15 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((ec + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ec + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> (ec + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (((ec + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((ec + 1 ) + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> (ec + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (((Znth (Znth i eu_data 0) degree_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i eu_data 0) degree_data 0) + 1 )) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (((Znth (Znth i eu_data 0) degree_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i eu_data 0) degree_data 0) + 1 )) ”
).

Definition solver_safety_wit_22_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (((Znth (Znth i eu_data 0) degree_data 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_22_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ ((INT_MIN) <= ((Znth (Znth i eu_data 0) degree_data 0) + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) ”
).

Definition solver_safety_wit_24_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_24_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ ((INT_MIN) <= ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "v" ) )) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "u" ) )) # Int  |-> (Znth i eu_data 0))
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)))) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)))) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ec" ) )) # Int  |-> ((ec + 1 ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (Pre nv k edges )) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "ok" ) )) # Int  |->_)
  **  (IntArray.full_shape retval_2 nv )
  **  ((( &( "d" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full_shape retval nv )
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (Pre nv k edges )) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  (IntArray.full_shape retval_2 nv )
  **  ((( &( "d" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full_shape retval nv )
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH2 : (BFSResult nv edges a second_parent second_dist b )) (PreH3 : (0 <= a)) (PreH4 : (a < nv)) (PreH5 : (0 <= b)) (PreH6 : (b < nv)) (PreH7 : (ok = 1)) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (GraphPre nv edges )) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full d nv second_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((2 * k ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * k )) ”
.

Definition solver_safety_wit_31 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH2 : (BFSResult nv edges a second_parent second_dist b )) (PreH3 : (0 <= a)) (PreH4 : (a < nv)) (PreH5 : (0 <= b)) (PreH6 : (b < nv)) (PreH7 : (ok = 1)) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (GraphPre nv edges )) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full d nv second_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_32 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : ((Znth b second_dist 0) <> (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full d nv second_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_33 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : ((Znth b second_dist 0) <> (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "i" ) )) # Int64  |->_)
  **  ((( &( "center" ) )) # Int  |-> b)
  **  (IntArray.full d nv second_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_34 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : ((Znth b second_dist 0) = (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "i" ) )) # Int64  |->_)
  **  ((( &( "center" ) )) # Int  |-> b)
  **  (IntArray.full d nv second_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_35 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  (IntArray.full p nv second_parent )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "center" ) )) # Int  |-> (Znth center second_parent 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv second_dist )
|--
  “ ((i + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  (IntArray.full p nv second_parent )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "center" ) )) # Int  |-> (Znth center second_parent 0))
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv second_dist )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i >= k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )) (PreH19 : (ok = 0)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv second_dist )
|--
  “ False ”
.

Definition solver_safety_wit_38 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ec = ((2 * nv ) - 2 ))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok )) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center )) (PreH18 : (ok <> 0)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv second_dist )
|--
  “ False ”
.

Definition solver_safety_wit_39 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (center: Z) (p: Z) (d: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges center parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv ) - 2 ))) (PreH13 : (0 <= center)) (PreH14 : (center < nv)) (PreH15 : (AncestorAfter second_parent b k center )) (PreH16 : ((Znth b second_dist 0) = (2 * k ))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv parent_data )
  **  (IntArray.full d nv dist_data )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_40 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ec = ((2 * nv ) - 2 ))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok )) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center )) (PreH18 : (ok = 0)),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv second_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv second_dist )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_41 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) = k)) (PreH2 : ((Znth v center_dist 0) <= k)) (PreH3 : (v < nv)) (PreH4 : (ok <> 0)) (PreH5 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH6 : (BFSResult nv edges a second_parent second_dist b )) (PreH7 : (GraphPre nv edges )) (PreH8 : (1 <= k)) (PreH9 : (k <= 1000000000)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH12 : (ec = ((2 * nv ) - 2 ))) (PreH13 : (0 <= v)) (PreH14 : (v <= nv)) (PreH15 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) >= k)) (PreH2 : ((Znth v center_dist 0) <> k)) (PreH3 : ((Znth v center_dist 0) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok <> 0)) (PreH6 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH7 : (BFSResult nv edges a second_parent second_dist b )) (PreH8 : (GraphPre nv edges )) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (0 <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ False ”
.

Definition solver_safety_wit_43 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) < k)) (PreH2 : ((Znth v degree_data 0) = 1)) (PreH3 : ((Znth v center_dist 0) = k)) (PreH4 : ((Znth v center_dist 0) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok <> 0)) (PreH7 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH8 : (BFSResult nv edges a second_parent second_dist b )) (PreH9 : (GraphPre nv edges )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH13 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH14 : (ec = ((2 * nv ) - 2 ))) (PreH15 : (0 <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ False ”
.

Definition solver_safety_wit_44 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v = center)) (PreH2 : ((Znth v center_dist 0) < k)) (PreH3 : ((Znth v center_dist 0) <> k)) (PreH4 : ((Znth v center_dist 0) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok <> 0)) (PreH7 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH8 : (BFSResult nv edges a second_parent second_dist b )) (PreH9 : (GraphPre nv edges )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH13 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH14 : (ec = ((2 * nv ) - 2 ))) (PreH15 : (0 <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_45 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v <> center)) (PreH2 : ((Znth v degree_data 0) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ False ”
.

Definition solver_safety_wit_46 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v = center)) (PreH2 : (v <> center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ False ”
.

Definition solver_safety_wit_47 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v <> center)) (PreH2 : (v <> center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition solver_safety_wit_48 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) <> 1)) (PreH2 : ((Znth v center_dist 0) = k)) (PreH3 : ((Znth v center_dist 0) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok <> 0)) (PreH6 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH7 : (BFSResult nv edges a second_parent second_dist b )) (PreH8 : (GraphPre nv edges )) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (0 <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_49 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) > k)) (PreH2 : (v < nv)) (PreH3 : (ok <> 0)) (PreH4 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH5 : (BFSResult nv edges a second_parent second_dist b )) (PreH6 : (GraphPre nv edges )) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH11 : (ec = ((2 * nv ) - 2 ))) (PreH12 : (0 <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_50 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_51 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_52 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) <> 1)) (PreH2 : ((Znth v center_dist 0) = k)) (PreH3 : ((Znth v center_dist 0) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok <> 0)) (PreH6 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH7 : (BFSResult nv edges a second_parent second_dist b )) (PreH8 : (GraphPre nv edges )) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (0 <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_53 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) <> 1)) (PreH2 : ((Znth v center_dist 0) = k)) (PreH3 : ((Znth v center_dist 0) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok <> 0)) (PreH6 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH7 : (BFSResult nv edges a second_parent second_dist b )) (PreH8 : (GraphPre nv edges )) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (0 <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_54 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) > k)) (PreH2 : (v < nv)) (PreH3 : (ok <> 0)) (PreH4 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH5 : (BFSResult nv edges a second_parent second_dist b )) (PreH6 : (GraphPre nv edges )) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH11 : (ec = ((2 * nv ) - 2 ))) (PreH12 : (0 <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_55 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) > k)) (PreH2 : (v < nv)) (PreH3 : (ok <> 0)) (PreH4 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH5 : (BFSResult nv edges a second_parent second_dist b )) (PreH6 : (GraphPre nv edges )) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH11 : (ec = ((2 * nv ) - 2 ))) (PreH12 : (0 <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_59 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_60 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) >= 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_61 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) >= 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_62 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data 0) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_63 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data 0) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_64 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) >= k)) (PreH2 : ((Znth v degree_data 0) = 1)) (PreH3 : ((Znth v center_dist 0) = k)) (PreH4 : ((Znth v center_dist 0) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok <> 0)) (PreH7 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH8 : (BFSResult nv edges a second_parent second_dist b )) (PreH9 : (GraphPre nv edges )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH13 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH14 : (ec = ((2 * nv ) - 2 ))) (PreH15 : (0 <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_65 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) >= k)) (PreH2 : ((Znth v degree_data 0) = 1)) (PreH3 : ((Znth v center_dist 0) = k)) (PreH4 : ((Znth v center_dist 0) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok <> 0)) (PreH7 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH8 : (BFSResult nv edges a second_parent second_dist b )) (PreH9 : (GraphPre nv edges )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH13 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH14 : (ec = ((2 * nv ) - 2 ))) (PreH15 : (0 <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.undef_full retval_4 ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> retval_4)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  EX (head_p: Z)  (to_p: Z)  (next_p: Z)  (deg_p: Z)  (head_init: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (head_init)) = 0) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> ((Znth q head_init 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  ((( &( "nn" ) )) # Int  |-> nv)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 0 head_init )
  **  (IntArray.undef_seg head_p 0 nv )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> ((Znth q (@nil Z) 0) = (-1))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (GraphPre nv edges ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
|--
  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> ((Znth q (@nil Z) 0) = (-1))) ”
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
|--
  “ (GraphPre nv edges ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH11 : (Pre nv k edges )) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
|--
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
.

Definition solver_entail_wit_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.seg head_p 0 (i + 1 ) ((@app Z) (head_init) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg head_p (i + 1 ) nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  EX (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_init_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nv) ”
  &&  “ (((@Zlength Z) (head_init_2)) = (i + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (i + 1 ))) -> ((Znth q head_init_2 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.seg head_p_2 0 (i + 1 ) head_init_2 )
  **  (IntArray.undef_seg head_p_2 (i + 1 ) nv )
  **  (IntArray.undef_full to_p_2 ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p_2 ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p_2 nv ((@repeat_Z Z) (0) (nv)) )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q < (i + 1 ))) -> ((Znth q ((@app Z) (head_init) (((@cons Z) ((-1)) ((@nil Z))))) 0) = (-1))) ”
  &&  “ (((@Zlength Z) (((@app Z) (head_init) (((@cons Z) ((-1)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  forall (q : Z), (((0 <= q) /\ (q < (i + 1 ))) -> ((Znth q ((@app Z) (head_init) (((@cons Z) ((-1)) ((@nil Z))))) 0) = (-1)))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) (((@app Z) (head_init) (((@cons Z) ((-1)) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 i head_init )
  **  (IntArray.undef_seg head_p i nv )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  EX (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data: (@list Z))  (to_done: (@list Z))  (next_done: (@list Z))  (degree_data: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (nv - 1 )) ”
  &&  “ (0 = (2 * 0 )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = 0) ”
  &&  “ (((@Zlength Z) (next_done)) = 0) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges 0 head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges 0 degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data )
  **  (IntArray.seg to_p_2 0 0 to_done )
  **  (IntArray.undef_seg to_p_2 0 ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p_2 0 0 next_done )
  **  (IntArray.undef_seg next_p_2 0 ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p_2 nv degree_data )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  TT && emp 
|--
  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ (DegreePrefix nv edges 0 ((@repeat_Z Z) (0) (nv)) ) ”
  &&  “ (AdjacencyBuildState nv edges 0 head_init (@nil Z) (@nil Z) ) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (nv)))) = nv) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  forall (index : Z), (CurrentEdgeFresh edges index )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (DegreePrefix nv edges 0 ((@repeat_Z Z) (0) (nv)) )
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (AdjacencyBuildState nv edges 0 head_init (@nil Z) (@nil Z) )
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) (((@repeat_Z Z) (0) (nv)))) = nv)
.

Definition solver_entail_wit_3_split_goal_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_3_split_goal_6 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_4 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)))) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  EX (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_done_2: (@list Z))  (next_done_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (nv - 1 )) ”
  &&  “ (((ec + 1 ) + 1 ) = (2 * (i + 1 ) )) ”
  &&  “ (((@Zlength Z) (head_data_2)) = nv) ”
  &&  “ (((@Zlength Z) (to_done_2)) = ((ec + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (next_done_2)) = ((ec + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (degree_data_2)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges (i + 1 ) head_data_2 to_done_2 next_done_2 ) ”
  &&  “ (DegreePrefix nv edges (i + 1 ) degree_data_2 ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.seg to_p_2 0 ((ec + 1 ) + 1 ) to_done_2 )
  **  (IntArray.undef_seg to_p_2 ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p_2 0 ((ec + 1 ) + 1 ) next_done_2 )
  **  (IntArray.undef_seg next_p_2 ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  TT && emp 
|--
  “ (DegreePrefix nv edges (i + 1 ) ((@replace_Znth Z) ((Znth i ev_data 0)) (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)))) ) ”
  &&  “ (AdjacencyBuildState nv edges (i + 1 ) ((@replace_Znth Z) ((Znth i ev_data 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)))) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)) 0)) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((Znth i ev_data 0)) (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)))))) = nv) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)) 0)) ((@nil Z))))))) = (((2 * i ) + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))))) = (((2 * i ) + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((Znth i ev_data 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)))))) = nv) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (DegreePrefix nv edges (i + 1 ) ((@replace_Znth Z) ((Znth i ev_data 0)) (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)))) )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (AdjacencyBuildState nv edges (i + 1 ) ((@replace_Znth Z) ((Znth i ev_data 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)))) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)) 0)) ((@nil Z))))) )
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) (((@replace_Znth Z) ((Znth i ev_data 0)) (((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)))))) = nv)
.

Definition solver_entail_wit_4_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) (((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)) 0)) ((@nil Z))))))) = (((2 * i ) + 1 ) + 1 ))
.

Definition solver_entail_wit_4_split_goal_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) (((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))))) = (((2 * i ) + 1 ) + 1 ))
.

Definition solver_entail_wit_4_split_goal_6 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (((@Zlength Z) (((@replace_Znth Z) ((Znth i ev_data 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) ((2 * i )) (head_data)))))) = nv)
.

Definition solver_entail_wit_5 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  EX (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data: (@list Z))  (next_data: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  TT && emp 
|--
  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (AdjacencyModel nv edges head_data to_done next_done ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (DegreePrefix nv edges (nv - 1 ) degree_data )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (AdjacencyModel nv edges head_data to_done next_done )
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (GraphPre nv edges )
.

Definition solver_entail_wit_6 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges 0 parent_data dist_data retval_3 )) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (Pre nv k edges )) (PreH10 : (GraphPre nv edges )) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full retval nv parent_data )
  **  (IntArray.full retval_2 nv dist_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  EX (first_parent: (@list Z))  (first_dist: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent first_dist retval_3 ) ”
  &&  “ (1 = 1) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full_shape retval nv )
  **  (IntArray.full_shape retval_2 nv )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges 0 parent_data dist_data retval_3 )) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (Pre nv k edges )) (PreH10 : (GraphPre nv edges )) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full retval nv parent_data )
  **  (IntArray.full retval_2 nv dist_data )
|--
  EX (first_parent: (@list Z))  (first_dist: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent first_dist retval_3 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  (IntArray.full_shape retval nv )
  **  (IntArray.full_shape retval_2 nv )
).

Definition solver_entail_wit_7 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (p: Z) (d: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges a parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv parent_data )
  **  (IntArray.full d nv dist_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent: (@list Z))  (second_dist: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist retval ) ”
  &&  “ (0 <= a) ”
  &&  “ (a < nv) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < nv) ”
  &&  “ (ok = 1) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges a parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  TT && emp 
|--
  “ (retval < nv) ”
  &&  “ (0 <= retval) ”
  &&  “ (a < nv) ”
  &&  “ (0 <= a) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges a parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (retval < nv)
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges a parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (0 <= retval)
.

Definition solver_entail_wit_7_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges a parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (a < nv)
.

Definition solver_entail_wit_7_split_goal_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges a parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv ) - 2 ))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (0 <= a)
.

Definition solver_entail_wit_8_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : ((Znth b second_dist 0) <> (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full d nv second_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist_2 b 0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 <= b) ”
  &&  “ (b < nv) ”
  &&  “ (AncestorAfter second_parent_2 b 0 b ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv second_parent_2 )
  **  (IntArray.full d nv second_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z)  (PreH1 : ((Znth b second_dist 0) <> (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  TT && emp 
|--
  “ (AncestorAfter second_parent b 0 b ) ”
  &&  “ (DiameterDecision k second_dist b 0 ) ”
  &&  emp
).

Definition solver_entail_wit_8_1_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z)  (PreH1 : ((Znth b second_dist 0) <> (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (AncestorAfter second_parent b 0 b )
.

Definition solver_entail_wit_8_1_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z)  (PreH1 : ((Znth b second_dist 0) <> (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (DiameterDecision k second_dist b 0 )
.

Definition solver_entail_wit_8_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : ((Znth b second_dist 0) = (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full d nv second_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist_2 b ok ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 <= b) ”
  &&  “ (b < nv) ”
  &&  “ (AncestorAfter second_parent_2 b 0 b ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv second_parent_2 )
  **  (IntArray.full d nv second_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z)  (PreH1 : ((Znth b second_dist 0) = (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  TT && emp 
|--
  “ (AncestorAfter second_parent b 0 b ) ”
  &&  “ (DiameterDecision k second_dist b 1 ) ”
  &&  emp
).

Definition solver_entail_wit_8_2_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z)  (PreH1 : ((Znth b second_dist 0) = (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (AncestorAfter second_parent b 0 b )
.

Definition solver_entail_wit_8_2_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z)  (PreH1 : ((Znth b second_dist 0) = (2 * k ))) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (0 <= a)) (PreH5 : (a < nv)) (PreH6 : (0 <= b)) (PreH7 : (b < nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges )) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH16 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (DiameterDecision k second_dist b 1 )
.

Definition solver_entail_wit_9 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  (IntArray.full p nv second_parent )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv second_dist )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist_2 b ok ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= k) ”
  &&  “ (0 <= (Znth center second_parent 0)) ”
  &&  “ ((Znth center second_parent 0) < nv) ”
  &&  “ (AncestorAfter second_parent_2 b (i + 1 ) (Znth center second_parent 0) ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv second_parent_2 )
  **  (IntArray.full d nv second_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  TT && emp 
|--
  “ (AncestorAfter second_parent b (i + 1 ) (Znth center second_parent 0) ) ”
  &&  “ ((Znth center second_parent 0) < nv) ”
  &&  “ (0 <= (Znth center second_parent 0)) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  (AncestorAfter second_parent b (i + 1 ) (Znth center second_parent 0) )
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  ((Znth center second_parent 0) < nv)
.

Definition solver_entail_wit_9_split_goal_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  (0 <= (Znth center second_parent 0))
.

Definition solver_entail_wit_10_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ec = ((2 * nv ) - 2 ))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok )) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center )) (PreH18 : (ok = 0)),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  “ (ok = 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist b ok ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent b i center ) ”
  &&  “ (ok = 0) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
.

Definition solver_entail_wit_10_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i >= k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )) (PreH19 : (ok = 0)),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  “ (ok = 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist b ok ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent b i center ) ”
  &&  “ (ok = 0) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
.

Definition solver_entail_wit_11_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ec = ((2 * nv ) - 2 ))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok )) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center )) (PreH18 : (ok <> 0)),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  “ (i >= k) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist b ok ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent b i center ) ”
  &&  “ (ok <> 0) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
.

Definition solver_entail_wit_11_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i >= k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )) (PreH19 : (ok <> 0)),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  “ (i >= k) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist b ok ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent b i center ) ”
  &&  “ (ok <> 0) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
.

Definition solver_entail_wit_12 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i >= k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )) (PreH19 : (ok <> 0)),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ok = 1) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent_2 b k center ) ”
  &&  “ ((Znth b second_dist_2 0) = (2 * k )) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full_shape p nv )
  **  (IntArray.full_shape d nv )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i >= k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )) (PreH19 : (ok <> 0)),
  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ok = 1) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent_2 b k center ) ”
  &&  “ ((Znth b second_dist_2 0) = (2 * k )) ”
  &&  (IntArray.full_shape p nv )
  **  (IntArray.full_shape d nv )
).

Definition solver_entail_wit_13_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (center: Z) (p: Z) (d: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges center parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv ) - 2 ))) (PreH13 : (0 <= center)) (PreH14 : (center < nv)) (PreH15 : (AncestorAfter second_parent b k center )) (PreH16 : ((Znth b second_dist 0) = (2 * k ))),
  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv parent_data )
  **  (IntArray.full d nv dist_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent: (@list Z))  (center_dist: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data_2 0 ok ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (center: Z) (retval: Z) (parent_data: (@list Z)) (dist_data: (@list Z))  (PreH1 : (BFSResult nv edges center parent_data dist_data retval )) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv ) - 2 ))) (PreH13 : (0 <= center)) (PreH14 : (center < nv)) (PreH15 : (AncestorAfter second_parent b k center )) (PreH16 : ((Znth b second_dist 0) = (2 * k ))),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center parent_data dist_data degree_data 0 1 ) ”
  &&  emp
).

Definition solver_entail_wit_13_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ec = ((2 * nv ) - 2 ))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok )) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center )) (PreH18 : (ok = 0)),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent: (@list Z))  (center_dist: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data_2 0 ok ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH6 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH7 : (ec = ((2 * nv ) - 2 ))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok )) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= center)) (PreH16 : (center < nv)) (PreH17 : (AncestorAfter second_parent b i center )) (PreH18 : (ok = 0)),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center second_parent second_dist degree_data 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_14_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) <> 1)) (PreH2 : ((Znth v center_dist 0) = k)) (PreH3 : ((Znth v center_dist 0) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok <> 0)) (PreH6 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH7 : (BFSResult nv edges a second_parent second_dist b )) (PreH8 : (GraphPre nv edges )) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (0 <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1 ) 0 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : ((Znth v degree_data 0) <> 1)) (PreH2 : ((Znth v center_dist 0) = k)) (PreH3 : ((Znth v center_dist 0) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok <> 0)) (PreH6 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH7 : (BFSResult nv edges a second_parent second_dist b )) (PreH8 : (GraphPre nv edges )) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (0 <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv (Znth v center_dist 0) edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_14_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) > k)) (PreH2 : (v < nv)) (PreH3 : (ok <> 0)) (PreH4 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH5 : (BFSResult nv edges a second_parent second_dist b )) (PreH6 : (GraphPre nv edges )) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH11 : (ec = ((2 * nv ) - 2 ))) (PreH12 : (0 <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1 ) 0 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : ((Znth v center_dist 0) > k)) (PreH2 : (v < nv)) (PreH3 : (ok <> 0)) (PreH4 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH5 : (BFSResult nv edges a second_parent second_dist b )) (PreH6 : (GraphPre nv edges )) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH11 : (ec = ((2 * nv ) - 2 ))) (PreH12 : (0 <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_14_3 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1 ) 0 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : ((Znth v degree_data 0) < 3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= (center + 1 )) ”
  &&  “ ((center + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (center + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_14_4 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) < 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1 ) 0 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : ((Znth v degree_data 0) < 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_14_5 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) >= 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1 ) ok ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : ((Znth v degree_data 0) >= 4)) (PreH2 : (v <> center)) (PreH3 : (v <> center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1 ) ok ) ”
  &&  emp
).

Definition solver_entail_wit_14_6 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data 0) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1 ) ok ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data 0) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist 0) < k)) (PreH5 : ((Znth v center_dist 0) <> k)) (PreH6 : ((Znth v center_dist 0) <= k)) (PreH7 : (v < nv)) (PreH8 : (ok <> 0)) (PreH9 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH10 : (BFSResult nv edges a second_parent second_dist b )) (PreH11 : (GraphPre nv edges )) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH16 : (ec = ((2 * nv ) - 2 ))) (PreH17 : (0 <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= (center + 1 )) ”
  &&  “ ((center + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (center + 1 ) ok ) ”
  &&  emp
).

Definition solver_entail_wit_14_7 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) >= k)) (PreH2 : ((Znth v degree_data 0) = 1)) (PreH3 : ((Znth v center_dist 0) = k)) (PreH4 : ((Znth v center_dist 0) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok <> 0)) (PreH7 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH8 : (BFSResult nv edges a second_parent second_dist b )) (PreH9 : (GraphPre nv edges )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH13 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH14 : (ec = ((2 * nv ) - 2 ))) (PreH15 : (0 <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (BFSResult nv edges 0 first_parent_2 first_dist_2 a ) ”
  &&  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data_2 ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1 ) ok ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : ((Znth v center_dist 0) >= k)) (PreH2 : ((Znth v degree_data 0) = 1)) (PreH3 : ((Znth v center_dist 0) = k)) (PreH4 : ((Znth v center_dist 0) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok <> 0)) (PreH7 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH8 : (BFSResult nv edges a second_parent second_dist b )) (PreH9 : (GraphPre nv edges )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH13 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH14 : (ec = ((2 * nv ) - 2 ))) (PreH15 : (0 <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b ) ”
  &&  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= nv) ”
  &&  “ (SolverDecision nv (Znth v center_dist 0) edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1 ) ok ) ”
  &&  emp
).

Definition solver_entail_wit_15_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (0 <= v)) (PreH11 : (v <= nv)) (PreH12 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : (ok = 0)) (PreH2 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH3 : (BFSResult nv edges a second_parent second_dist b )) (PreH4 : (GraphPre nv edges )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH8 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH9 : (ec = ((2 * nv ) - 2 ))) (PreH10 : (0 <= v)) (PreH11 : (v <= nv)) (PreH12 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent center_dist degree_data 0 ) ”
  &&  “ (Spec nv k edges 0 ) ”
  &&  emp
).

Definition solver_entail_wit_15_2 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v >= nv)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH9 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH10 : (ec = ((2 * nv ) - 2 ))) (PreH11 : (0 <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z))  (center_parent_2: (@list Z))  (center_dist_2: (@list Z))  (head_p_2: Z)  (to_p_2: Z)  (next_p_2: Z)  (deg_p_2: Z)  (head_data_2: (@list Z))  (to_data_2: (@list Z))  (next_data_2: (@list Z))  (degree_data_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2 ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p_2)
  **  ((( &( "to" ) )) # Ptr  |-> to_p_2)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p_2)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p_2)
  **  (IntArray.full head_p_2 nv head_data_2 )
  **  (IntArray.full to_p_2 ((2 * nv ) - 2 ) to_data_2 )
  **  (IntArray.full next_p_2 ((2 * nv ) - 2 ) next_data_2 )
  **  (IntArray.full deg_p_2 nv degree_data_2 )
  **  (IntArray.full p nv center_parent_2 )
  **  (IntArray.full d nv center_dist_2 )
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (k: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z)  (PreH1 : (v >= nv)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH9 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH10 : (ec = ((2 * nv ) - 2 ))) (PreH11 : (0 <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  TT && emp 
|--
  EX (first_parent_2: (@list Z))  (first_dist_2: (@list Z))  (second_parent_2: (@list Z))  (second_dist_2: (@list Z)) ,
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent center_dist degree_data ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  emp
).

Definition solver_return_wit_1 :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  EX (head_after: Z)  (to_after: Z)  (next_after: Z)  (deg_after: Z) ,
  “ (Spec nv k edges ok ) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_after)
  **  ((( &( "to" ) )) # Ptr  |-> to_after)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_after)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_after)
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
|--
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
).

Definition solver_return_wit_1_split_goal_spatial :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
|--
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
.

Definition solver_partial_solve_wit_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (head_before: Z) (to_before: Z) (next_before: Z) (deg_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= nv)) (PreH2 : (nv <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH7 : (Pre nv k edges )) (PreH8 : (nn = nv)) (PreH9 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH10 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> head_before)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_before)
|--
  “ (0 <= nv) ”
  &&  “ ((nn * sizeof(INT) ) = (nv * sizeof(INT) )) ”
  &&  “ (1 <= nv) ”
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
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> head_before)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_before)
.

Definition solver_partial_solve_wit_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (to_before: Z) (next_before: Z) (deg_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH8 : (Pre nv k edges )) (PreH9 : (nn = nv)) (PreH10 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH11 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.undef_full retval nv )
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_before)
|--
  “ (0 <= nv) ”
  &&  “ (nn = nv) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (retval <> 0) ”
  &&  “ (1 <= nv) ”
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
  &&  (IntArray.undef_full retval nv )
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_before)
.

Definition solver_partial_solve_wit_3 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (to_before: Z) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH9 : (Pre nv k edges )) (PreH10 : (nn = nv)) (PreH11 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH12 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
  &&  “ ((((2 * nn ) - 2 ) * sizeof(INT) ) = (((2 * nv ) - 2 ) * sizeof(INT) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (1 <= nv) ”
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
  &&  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> to_before)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
.

Definition solver_partial_solve_wit_4 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (next_before: Z) (nn: Z) (k: Z) (eu: Z) (ev: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (edges)) = (nv - 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> ((((1 <= ((@fst Z Z) ((Znth i edges inhabitant)))) /\ (((@fst Z Z) ((Znth i edges inhabitant))) <= nv)) /\ (1 <= ((@snd Z Z) ((Znth i edges inhabitant))))) /\ (((@snd Z Z) ((Znth i edges inhabitant))) <= nv)))) (PreH10 : (Pre nv k edges )) (PreH11 : (nn = nv)) (PreH12 : (((@Zlength Z) (eu_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH13 : (((@Zlength Z) (ev_data)) = ((@Zlength (Z * Z)) (edges)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = (((@fst Z Z) ((Znth i edges inhabitant))) - 1 )) /\ ((Znth i ev_data 0) = (((@snd Z Z) ((Znth i edges inhabitant))) - 1 ))))),
  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
  &&  “ ((((2 * nn ) - 2 ) * sizeof(INT) ) = (((2 * nv ) - 2 ) * sizeof(INT) )) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (1 <= nv) ”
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
  &&  (IntArray.undef_full retval_3 ((2 * nv ) - 2 ) )
  **  (IntArray.full retval_2 nv ((@repeat_Z Z) (0) (nv)) )
  **  (IntArray.undef_full retval nv )
  **  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "head" ) )) # Ptr  |-> retval)
  **  ((( &( "to" ) )) # Ptr  |-> retval_3)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_before)
  **  ((( &( "deg" ) )) # Ptr  |-> retval_2)
.

Definition solver_partial_solve_wit_5 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_init: (@list Z)) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (0 <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Z) (head_init)) = i)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 i head_init )
  **  (IntArray.undef_seg head_p i nv )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
|--
  “ (i < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nv) ”
  &&  “ (((@Zlength Z) (head_init)) = i) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < i)) -> ((Znth q head_init 0) = (-1))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((head_p + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg head_p (i + 1 ) nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg head_p 0 i head_init )
  **  (IntArray.undef_full to_p ((2 * nv ) - 2 ) )
  **  (IntArray.undef_full next_p ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv ((@repeat_Z Z) (0) (nv)) )
.

Definition solver_partial_solve_wit_6 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((ev + (i * sizeof(INT)))) # Int  |-> (Znth i ev_data 0))
  **  (IntArray.missing_i ev i 0 (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_7 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((eu + (i * sizeof(INT)))) # Int  |-> (Znth i eu_data 0))
  **  (IntArray.missing_i eu i 0 (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_8 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.undef_seg to_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((to_p + (ec * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 ec to_done )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_9 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((head_p + ((Znth i eu_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i eu_data 0) head_data 0))
  **  (IntArray.missing_i head_p (Znth i eu_data 0) 0 nv head_data )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_10 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.undef_seg next_p ec ((2 * nv ) - 2 ) )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((next_p + (ec * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.seg next_p 0 ec next_done )
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_11 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((head_p + ((Znth i eu_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i head_p (Znth i eu_data 0) 0 nv head_data )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_12 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((to_p + ((ec + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 (ec + 1 ) ((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z))))) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_13 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((head_p + ((Znth i ev_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0))
  **  (IntArray.missing_i head_p (Znth i ev_data 0) 0 nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_14 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p (ec + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((next_p + ((ec + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg next_p 0 (ec + 1 ) ((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z))))) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_15 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((head_p + ((Znth i ev_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i head_p (Znth i ev_data 0) 0 nv ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_16 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((deg_p + ((Znth i eu_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i eu_data 0) degree_data 0))
  **  (IntArray.missing_i deg_p (Znth i eu_data 0) 0 nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
.

Definition solver_partial_solve_wit_17 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((deg_p + ((Znth i eu_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i deg_p (Znth i eu_data 0) 0 nv degree_data )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
.

Definition solver_partial_solve_wit_18 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((deg_p + ((Znth i ev_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) 0))
  **  (IntArray.missing_i deg_p (Znth i ev_data 0) 0 nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
.

Definition solver_partial_solve_wit_19 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_done: (@list Z)) (next_done: (@list Z)) (degree_data: (@list Z)) (i: Z) (ec: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (0 <= i)) (PreH8 : (i <= (nv - 1 ))) (PreH9 : (ec = (2 * i ))) (PreH10 : (((@Zlength Z) (head_data)) = nv)) (PreH11 : (((@Zlength Z) (to_done)) = ec)) (PreH12 : (((@Zlength Z) (next_done)) = ec)) (PreH13 : (((@Zlength Z) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done )) (PreH15 : (DegreePrefix nv edges i degree_data )) (PreH16 : forall (index : Z), (CurrentEdgeFresh edges index )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 ))))),
  (IntArray.full deg_p nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
|--
  “ ((i + 1 ) < nv) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (nv - 1 )) ”
  &&  “ (ec = (2 * i )) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (((@Zlength Z) (to_done)) = ec) ”
  &&  “ (((@Zlength Z) (next_done)) = ec) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (AdjacencyBuildState nv edges i head_data to_done next_done ) ”
  &&  “ (DegreePrefix nv edges i degree_data ) ”
  &&  “ forall (index : Z), (CurrentEdgeFresh edges index ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (nv - 1 ))) -> ((((((0 <= (Znth j eu_data 0)) /\ ((Znth j eu_data 0) < nv)) /\ (0 <= (Znth j ev_data 0))) /\ ((Znth j ev_data 0) < nv)) /\ ((Znth j eu_data 0) = (((@fst Z Z) ((Znth j edges inhabitant))) - 1 ))) /\ ((Znth j ev_data 0) = (((@snd Z Z) ((Znth j edges inhabitant))) - 1 )))) ”
  &&  (((deg_p + ((Znth i ev_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i deg_p (Znth i ev_data 0) 0 nv ((@replace_Znth Z) ((Znth i eu_data 0)) (((Znth (Znth i eu_data 0) degree_data 0) + 1 )) (degree_data)) )
  **  (IntArray.full head_p nv ((@replace_Znth Z) ((Znth i ev_data 0)) ((ec + 1 )) (((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)))) )
  **  (IntArray.seg next_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (next_done) (((@cons Z) ((Znth (Znth i eu_data 0) head_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth (Znth i ev_data 0) ((@replace_Znth Z) ((Znth i eu_data 0)) (ec) (head_data)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg next_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.seg to_p 0 ((ec + 1 ) + 1 ) ((@app Z) (((@app Z) (to_done) (((@cons Z) ((Znth i ev_data 0)) ((@nil Z)))))) (((@cons Z) ((Znth i eu_data 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_p ((ec + 1 ) + 1 ) ((2 * nv ) - 2 ) )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
.

Definition solver_partial_solve_wit_20 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z)  (PreH1 : (ec = ((2 * nv ) - 2 ))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges )) (PreH7 : (GraphPre nv edges )) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH9 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (0 <= nv) ”
  &&  “ ((nv * sizeof(INT) ) = (nv * sizeof(INT) )) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_21 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (ec = ((2 * nv ) - 2 ))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre nv k edges )) (PreH8 : (GraphPre nv edges )) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full_shape retval nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (0 <= nv) ”
  &&  “ ((nv * sizeof(INT) ) = (nv * sizeof(INT) )) ”
  &&  “ (retval <> 0) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  (IntArray.full_shape retval nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_22 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (Pre nv k edges )) (PreH9 : (GraphPre nv edges )) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full_shape retval_2 nv )
  **  (IntArray.full_shape retval nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
|--
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre nv k edges ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape retval nv )
  **  (IntArray.full_shape retval_2 nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_23_pure :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH2 : (ok = 1)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (GraphPre nv edges )) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full_shape p nv )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full_shape d nv )
|--
  “ (a < nv) ”
  &&  “ (0 <= a) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ok <= INT_MAX)) (PreH5 : (nv <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (ec >= INT_MIN)) (PreH8 : (ok >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH12 : (ok = 1)) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (1 <= nv)) (PreH15 : (nv <= 100000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (GraphPre nv edges )) (PreH19 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH20 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full_shape p nv )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full_shape d nv )
|--
  “ (0 <= a) ”
  &&  “ (a < nv) ”
).

Definition solver_partial_solve_wit_23_pure_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ok <= INT_MAX)) (PreH5 : (nv <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (ec >= INT_MIN)) (PreH8 : (ok >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH12 : (ok = 1)) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (1 <= nv)) (PreH15 : (nv <= 100000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (GraphPre nv edges )) (PreH19 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH20 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full_shape p nv )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full_shape d nv )
|--
  “ (0 <= a) ”
.

Definition solver_partial_solve_wit_23_pure_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ok <= INT_MAX)) (PreH5 : (nv <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (ec >= INT_MIN)) (PreH8 : (ok >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH12 : (ok = 1)) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (1 <= nv)) (PreH15 : (nv <= 100000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (GraphPre nv edges )) (PreH19 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH20 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full_shape p nv )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full_shape d nv )
|--
  “ (a < nv) ”
.

Definition solver_partial_solve_wit_23_aux :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH2 : (ok = 1)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (GraphPre nv edges )) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full_shape p nv )
  **  (IntArray.full_shape d nv )
|--
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= a) ”
  &&  “ (a < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (ok = 1) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape p nv )
  **  (IntArray.full_shape d nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_23 := solver_partial_solve_wit_23_pure -> solver_partial_solve_wit_23_aux.

Definition solver_partial_solve_wit_24 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (p: Z) (d: Z)  (PreH1 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH2 : (BFSResult nv edges a second_parent second_dist b )) (PreH3 : (0 <= a)) (PreH4 : (a < nv)) (PreH5 : (0 <= b)) (PreH6 : (b < nv)) (PreH7 : (ok = 1)) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (GraphPre nv edges )) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH15 : (DegreePrefix nv edges (nv - 1 ) degree_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (0 <= a) ”
  &&  “ (a < nv) ”
  &&  “ (0 <= b) ”
  &&  “ (b < nv) ”
  &&  “ (ok = 1) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  (((d + (b * sizeof(INT)))) # Int  |-> (Znth b second_dist 0))
  **  (IntArray.missing_i d b 0 nv second_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
.

Definition solver_partial_solve_wit_25 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (ok: Z) (i: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (i < k)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH7 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH8 : (ec = ((2 * nv ) - 2 ))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok )) (PreH14 : (0 <= i)) (PreH15 : (i <= k)) (PreH16 : (0 <= center)) (PreH17 : (center < nv)) (PreH18 : (AncestorAfter second_parent b i center )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv second_parent )
  **  (IntArray.full d nv second_dist )
|--
  “ (i < k) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (DiameterDecision k second_dist b ok ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent b i center ) ”
  &&  (((p + (center * sizeof(INT)))) # Int  |-> (Znth center second_parent 0))
  **  (IntArray.missing_i p center 0 nv second_parent )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv second_dist )
.

Definition solver_partial_solve_wit_26 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ok: Z) (ec: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH2 : (BFSResult nv edges a second_parent second_dist b )) (PreH3 : (GraphPre nv edges )) (PreH4 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH5 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH6 : (ok = 1)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 100000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (ec = ((2 * nv ) - 2 ))) (PreH12 : (0 <= center)) (PreH13 : (center < nv)) (PreH14 : (AncestorAfter second_parent b k center )) (PreH15 : ((Znth b second_dist 0) = (2 * k ))),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full_shape p nv )
  **  (IntArray.full_shape d nv )
|--
  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ok = 1) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= center) ”
  &&  “ (center < nv) ”
  &&  “ (AncestorAfter second_parent b k center ) ”
  &&  “ ((Znth b second_dist 0) = (2 * k )) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full_shape p nv )
  **  (IntArray.full_shape d nv )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
.

Definition solver_partial_solve_wit_27 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v < nv)) (PreH2 : (ok <> 0)) (PreH3 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH4 : (BFSResult nv edges a second_parent second_dist b )) (PreH5 : (GraphPre nv edges )) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH9 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH10 : (ec = ((2 * nv ) - 2 ))) (PreH11 : (0 <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  “ (v < nv) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok ) ”
  &&  (((d + (v * sizeof(INT)))) # Int  |-> (Znth v center_dist 0))
  **  (IntArray.missing_i d v 0 nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
.

Definition solver_partial_solve_wit_28 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) <= k)) (PreH2 : (v < nv)) (PreH3 : (ok <> 0)) (PreH4 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH5 : (BFSResult nv edges a second_parent second_dist b )) (PreH6 : (GraphPre nv edges )) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH10 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH11 : (ec = ((2 * nv ) - 2 ))) (PreH12 : (0 <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
|--
  “ ((Znth v center_dist 0) <= k) ”
  &&  “ (v < nv) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok ) ”
  &&  (((d + (v * sizeof(INT)))) # Int  |-> (Znth v center_dist 0))
  **  (IntArray.missing_i d v 0 nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
.

Definition solver_partial_solve_wit_29 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) = k)) (PreH2 : ((Znth v center_dist 0) <= k)) (PreH3 : (v < nv)) (PreH4 : (ok <> 0)) (PreH5 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH6 : (BFSResult nv edges a second_parent second_dist b )) (PreH7 : (GraphPre nv edges )) (PreH8 : (1 <= k)) (PreH9 : (k <= 1000000000)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH12 : (ec = ((2 * nv ) - 2 ))) (PreH13 : (0 <= v)) (PreH14 : (v <= nv)) (PreH15 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
|--
  “ ((Znth v center_dist 0) = k) ”
  &&  “ ((Znth v center_dist 0) <= k) ”
  &&  “ (v < nv) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok ) ”
  &&  (((deg_p + (v * sizeof(INT)))) # Int  |-> (Znth v degree_data 0))
  **  (IntArray.missing_i deg_p v 0 nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
.

Definition solver_partial_solve_wit_30 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v center_dist 0) <> k)) (PreH2 : ((Znth v center_dist 0) <= k)) (PreH3 : (v < nv)) (PreH4 : (ok <> 0)) (PreH5 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH6 : (BFSResult nv edges a second_parent second_dist b )) (PreH7 : (GraphPre nv edges )) (PreH8 : (1 <= k)) (PreH9 : (k <= 1000000000)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH11 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH12 : (ec = ((2 * nv ) - 2 ))) (PreH13 : (0 <= v)) (PreH14 : (v <= nv)) (PreH15 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
|--
  “ ((Znth v center_dist 0) <> k) ”
  &&  “ ((Znth v center_dist 0) <= k) ”
  &&  “ (v < nv) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok ) ”
  &&  (((d + (v * sizeof(INT)))) # Int  |-> (Znth v center_dist 0))
  **  (IntArray.missing_i d v 0 nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
.

Definition solver_partial_solve_wit_31 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : ((Znth v degree_data 0) = 1)) (PreH2 : ((Znth v center_dist 0) = k)) (PreH3 : ((Znth v center_dist 0) <= k)) (PreH4 : (v < nv)) (PreH5 : (ok <> 0)) (PreH6 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH7 : (BFSResult nv edges a second_parent second_dist b )) (PreH8 : (GraphPre nv edges )) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH12 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH13 : (ec = ((2 * nv ) - 2 ))) (PreH14 : (0 <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
|--
  “ ((Znth v degree_data 0) = 1) ”
  &&  “ ((Znth v center_dist 0) = k) ”
  &&  “ ((Znth v center_dist 0) <= k) ”
  &&  “ (v < nv) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok ) ”
  &&  (((d + (v * sizeof(INT)))) # Int  |-> (Znth v center_dist 0))
  **  (IntArray.missing_i d v 0 nv center_dist )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
.

Definition solver_partial_solve_wit_32 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v = center)) (PreH2 : ((Znth v center_dist 0) < k)) (PreH3 : ((Znth v center_dist 0) <> k)) (PreH4 : ((Znth v center_dist 0) <= k)) (PreH5 : (v < nv)) (PreH6 : (ok <> 0)) (PreH7 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH8 : (BFSResult nv edges a second_parent second_dist b )) (PreH9 : (GraphPre nv edges )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH13 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH14 : (ec = ((2 * nv ) - 2 ))) (PreH15 : (0 <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
|--
  “ (v = center) ”
  &&  “ ((Znth v center_dist 0) < k) ”
  &&  “ ((Znth v center_dist 0) <> k) ”
  &&  “ ((Znth v center_dist 0) <= k) ”
  &&  “ (v < nv) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok ) ”
  &&  (((deg_p + (v * sizeof(INT)))) # Int  |-> (Znth v degree_data 0))
  **  (IntArray.missing_i deg_p v 0 nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
.

Definition solver_partial_solve_wit_33 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (a: Z) (b: Z) (ec: Z) (v: Z) (ok: Z) (center: Z) (p: Z) (d: Z)  (PreH1 : (v <> center)) (PreH2 : (v <> center)) (PreH3 : ((Znth v center_dist 0) < k)) (PreH4 : ((Znth v center_dist 0) <> k)) (PreH5 : ((Znth v center_dist 0) <= k)) (PreH6 : (v < nv)) (PreH7 : (ok <> 0)) (PreH8 : (BFSResult nv edges 0 first_parent first_dist a )) (PreH9 : (BFSResult nv edges a second_parent second_dist b )) (PreH10 : (GraphPre nv edges )) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data )) (PreH14 : (DegreePrefix nv edges (nv - 1 ) degree_data )) (PreH15 : (ec = ((2 * nv ) - 2 ))) (PreH16 : (0 <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok )),
  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
|--
  “ (v <> center) ”
  &&  “ (v <> center) ”
  &&  “ ((Znth v center_dist 0) < k) ”
  &&  “ ((Znth v center_dist 0) <> k) ”
  &&  “ ((Znth v center_dist 0) <= k) ”
  &&  “ (v < nv) ”
  &&  “ (ok <> 0) ”
  &&  “ (BFSResult nv edges 0 first_parent first_dist a ) ”
  &&  “ (BFSResult nv edges a second_parent second_dist b ) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  “ (DegreePrefix nv edges (nv - 1 ) degree_data ) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= nv) ”
  &&  “ (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok ) ”
  &&  (((deg_p + (v * sizeof(INT)))) # Int  |-> (Znth v degree_data 0))
  **  (IntArray.missing_i deg_p v 0 nv degree_data )
  **  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full p nv center_parent )
.

Definition solver_partial_solve_wit_34_pure :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (0 <= nv) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
).

Definition solver_partial_solve_wit_34_pure_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
.

Definition solver_partial_solve_wit_34_pure_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (head_data)) = nv) ”
.

Definition solver_partial_solve_wit_34_aux :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full head_p nv head_data )
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (head_data)) = nv) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  (IntArray.full head_p nv head_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
.

Definition solver_partial_solve_wit_34 := solver_partial_solve_wit_34_pure -> solver_partial_solve_wit_34_aux.

Definition solver_partial_solve_wit_35_pure :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (to_data)) = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= ((2 * nv ) - 2 )) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
  &&  “ (((@Zlength Z) (to_data)) = ((2 * nv ) - 2 )) ”
).

Definition solver_partial_solve_wit_35_pure_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
.

Definition solver_partial_solve_wit_35_pure_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (to_data)) = ((2 * nv ) - 2 )) ”
.

Definition solver_partial_solve_wit_35_aux :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
  &&  “ (((@Zlength Z) (to_data)) = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  (IntArray.full to_p ((2 * nv ) - 2 ) to_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
.

Definition solver_partial_solve_wit_35 := solver_partial_solve_wit_35_pure -> solver_partial_solve_wit_35_aux.

Definition solver_partial_solve_wit_36_pure :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (next_data)) = ((2 * nv ) - 2 )) ”
  &&  “ (0 <= ((2 * nv ) - 2 )) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
  &&  “ (((@Zlength Z) (next_data)) = ((2 * nv ) - 2 )) ”
).

Definition solver_partial_solve_wit_36_pure_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
.

Definition solver_partial_solve_wit_36_pure_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (next_data)) = ((2 * nv ) - 2 )) ”
.

Definition solver_partial_solve_wit_36_aux :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= ((2 * nv ) - 2 )) ”
  &&  “ (((@Zlength Z) (next_data)) = ((2 * nv ) - 2 )) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  (IntArray.full next_p ((2 * nv ) - 2 ) next_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
.

Definition solver_partial_solve_wit_36 := solver_partial_solve_wit_36_pure -> solver_partial_solve_wit_36_aux.

Definition solver_partial_solve_wit_37_pure :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (0 <= nv) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
).

Definition solver_partial_solve_wit_37_pure_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
.

Definition solver_partial_solve_wit_37_pure_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (degree_data)) = nv) ”
.

Definition solver_partial_solve_wit_37_aux :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (degree_data)) = nv) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  (IntArray.full deg_p nv degree_data )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
.

Definition solver_partial_solve_wit_37 := solver_partial_solve_wit_37_pure -> solver_partial_solve_wit_37_aux.

Definition solver_partial_solve_wit_38_pure :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (center_parent)) = nv) ”
  &&  “ (0 <= nv) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (center_parent)) = nv) ”
).

Definition solver_partial_solve_wit_38_pure_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
.

Definition solver_partial_solve_wit_38_pure_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p nv center_parent )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (center_parent)) = nv) ”
.

Definition solver_partial_solve_wit_38_aux :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full p nv center_parent )
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (center_parent)) = nv) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  (IntArray.full p nv center_parent )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full d nv center_dist )
.

Definition solver_partial_solve_wit_38 := solver_partial_solve_wit_38_pure -> solver_partial_solve_wit_38_aux.

Definition solver_partial_solve_wit_39_pure :=
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (center_dist)) = nv) ”
  &&  “ (0 <= nv) ”
) \/
(
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (center_dist)) = nv) ”
).

Definition solver_partial_solve_wit_39_pure_split_goal_1 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
.

Definition solver_partial_solve_wit_39_pure_split_goal_2 :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (p: Z) (d: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv ) - 2 ))) (PreH18 : (GraphPre nv edges )) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH20 : (Spec nv k edges ok )) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data )),
  ((( &( "nn" ) )) # Int  |-> nv)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "ec" ) )) # Int  |-> ec)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "center" ) )) # Int  |-> center)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (IntArray.full d nv center_dist )
|--
  “ (((@Zlength Z) (center_dist)) = nv) ”
.

Definition solver_partial_solve_wit_39_aux :=
forall (nv: Z) (edges: (@list (Z * Z))) (eu_data: (@list Z)) (ev_data: (@list Z)) (k: Z) (eu: Z) (ev: Z) (first_parent: (@list Z)) (first_dist: (@list Z)) (second_parent: (@list Z)) (second_dist: (@list Z)) (center_parent: (@list Z)) (center_dist: (@list Z)) (head_p: Z) (to_p: Z) (next_p: Z) (deg_p: Z) (head_data: (@list Z)) (to_data: (@list Z)) (next_data: (@list Z)) (degree_data: (@list Z)) (ec: Z) (ok: Z) (center: Z) (b: Z) (a: Z) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv ) - 2 ))) (PreH4 : (GraphPre nv edges )) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok )) (PreH6 : (Spec nv k edges ok )) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data )),
  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
  **  (IntArray.full d nv center_dist )
|--
  “ (0 <= nv) ”
  &&  “ (((@Zlength Z) (center_dist)) = nv) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (ec = ((2 * nv ) - 2 )) ”
  &&  “ (GraphPre nv edges ) ”
  &&  “ (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok ) ”
  &&  “ (Spec nv k edges ok ) ”
  &&  “ (AdjacencyModel nv edges head_data to_data next_data ) ”
  &&  (IntArray.full d nv center_dist )
  **  (IntArray.full eu (nv - 1 ) eu_data )
  **  (IntArray.full ev (nv - 1 ) ev_data )
  **  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "head" ) )) # Ptr  |-> head_p)
  **  ((( &( "to" ) )) # Ptr  |-> to_p)
  **  ((( &( "nxt" ) )) # Ptr  |-> next_p)
  **  ((( &( "deg" ) )) # Ptr  |-> deg_p)
.

Definition solver_partial_solve_wit_39 := solver_partial_solve_wit_39_pure -> solver_partial_solve_wit_39_aux.

Module Type VC_Correct.


Axiom proof_of_bfs_safety_wit_1 : bfs_safety_wit_1.
Axiom proof_of_bfs_safety_wit_2 : bfs_safety_wit_2.
Axiom proof_of_bfs_safety_wit_3 : bfs_safety_wit_3.
Axiom proof_of_bfs_safety_wit_4 : bfs_safety_wit_4.
Axiom proof_of_bfs_safety_wit_5 : bfs_safety_wit_5.
Axiom proof_of_bfs_safety_wit_6 : bfs_safety_wit_6.
Axiom proof_of_bfs_safety_wit_7 : bfs_safety_wit_7.
Axiom proof_of_bfs_safety_wit_8 : bfs_safety_wit_8.
Axiom proof_of_bfs_safety_wit_9 : bfs_safety_wit_9.
Axiom proof_of_bfs_safety_wit_10 : bfs_safety_wit_10.
Axiom proof_of_bfs_safety_wit_11 : bfs_safety_wit_11.
Axiom proof_of_bfs_safety_wit_12 : bfs_safety_wit_12.
Axiom proof_of_bfs_safety_wit_13 : bfs_safety_wit_13.
Axiom proof_of_bfs_safety_wit_14 : bfs_safety_wit_14.
Axiom proof_of_bfs_safety_wit_15 : bfs_safety_wit_15.
Axiom proof_of_bfs_safety_wit_16 : bfs_safety_wit_16.
Axiom proof_of_bfs_safety_wit_17 : bfs_safety_wit_17.
Axiom proof_of_bfs_safety_wit_18 : bfs_safety_wit_18.
Axiom proof_of_bfs_safety_wit_19 : bfs_safety_wit_19.
Axiom proof_of_bfs_safety_wit_20 : bfs_safety_wit_20.
Axiom proof_of_bfs_safety_wit_21 : bfs_safety_wit_21.
Axiom proof_of_bfs_entail_wit_1 : bfs_entail_wit_1.
Axiom proof_of_bfs_entail_wit_2 : bfs_entail_wit_2.
Axiom proof_of_bfs_entail_wit_3 : bfs_entail_wit_3.
Axiom proof_of_bfs_entail_wit_4_1 : bfs_entail_wit_4_1.
Axiom proof_of_bfs_entail_wit_4_2 : bfs_entail_wit_4_2.
Axiom proof_of_bfs_entail_wit_5_1 : bfs_entail_wit_5_1.
Axiom proof_of_bfs_entail_wit_5_2 : bfs_entail_wit_5_2.
Axiom proof_of_bfs_entail_wit_6 : bfs_entail_wit_6.
Axiom proof_of_bfs_entail_wit_7 : bfs_entail_wit_7.
Axiom proof_of_bfs_return_wit_1 : bfs_return_wit_1.
Axiom proof_of_bfs_partial_solve_wit_1 : bfs_partial_solve_wit_1.
Axiom proof_of_bfs_partial_solve_wit_2 : bfs_partial_solve_wit_2.
Axiom proof_of_bfs_partial_solve_wit_3 : bfs_partial_solve_wit_3.
Axiom proof_of_bfs_partial_solve_wit_4 : bfs_partial_solve_wit_4.
Axiom proof_of_bfs_partial_solve_wit_5 : bfs_partial_solve_wit_5.
Axiom proof_of_bfs_partial_solve_wit_6 : bfs_partial_solve_wit_6.
Axiom proof_of_bfs_partial_solve_wit_7 : bfs_partial_solve_wit_7.
Axiom proof_of_bfs_partial_solve_wit_8 : bfs_partial_solve_wit_8.
Axiom proof_of_bfs_partial_solve_wit_9 : bfs_partial_solve_wit_9.
Axiom proof_of_bfs_partial_solve_wit_10 : bfs_partial_solve_wit_10.
Axiom proof_of_bfs_partial_solve_wit_11 : bfs_partial_solve_wit_11.
Axiom proof_of_bfs_partial_solve_wit_12 : bfs_partial_solve_wit_12.
Axiom proof_of_bfs_partial_solve_wit_13 : bfs_partial_solve_wit_13.
Axiom proof_of_bfs_partial_solve_wit_14 : bfs_partial_solve_wit_14.
Axiom proof_of_bfs_partial_solve_wit_15 : bfs_partial_solve_wit_15.
Axiom proof_of_bfs_partial_solve_wit_16 : bfs_partial_solve_wit_16.
Axiom proof_of_bfs_partial_solve_wit_17 : bfs_partial_solve_wit_17.
Axiom proof_of_bfs_partial_solve_wit_18 : bfs_partial_solve_wit_18.
Axiom proof_of_bfs_partial_solve_wit_19 : bfs_partial_solve_wit_19.
Axiom proof_of_bfs_partial_solve_wit_20 : bfs_partial_solve_wit_20.
Axiom proof_of_bfs_partial_solve_wit_21 : bfs_partial_solve_wit_21.
Axiom proof_of_bfs_partial_solve_wit_22 : bfs_partial_solve_wit_22.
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
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Axiom proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Axiom proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Axiom proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Axiom proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Axiom proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Axiom proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Axiom proof_of_solver_safety_wit_59 : solver_safety_wit_59.
Axiom proof_of_solver_safety_wit_60 : solver_safety_wit_60.
Axiom proof_of_solver_safety_wit_61 : solver_safety_wit_61.
Axiom proof_of_solver_safety_wit_62 : solver_safety_wit_62.
Axiom proof_of_solver_safety_wit_63 : solver_safety_wit_63.
Axiom proof_of_solver_safety_wit_64 : solver_safety_wit_64.
Axiom proof_of_solver_safety_wit_65 : solver_safety_wit_65.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Axiom proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Axiom proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4.
Axiom proof_of_solver_entail_wit_14_5 : solver_entail_wit_14_5.
Axiom proof_of_solver_entail_wit_14_6 : solver_entail_wit_14_6.
Axiom proof_of_solver_entail_wit_14_7 : solver_entail_wit_14_7.
Axiom proof_of_solver_entail_wit_15_1 : solver_entail_wit_15_1.
Axiom proof_of_solver_entail_wit_15_2 : solver_entail_wit_15_2.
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
Axiom proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22.
Axiom proof_of_solver_partial_solve_wit_23_pure : solver_partial_solve_wit_23_pure.
Axiom proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23.
Axiom proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24.
Axiom proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25.
Axiom proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26.
Axiom proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27.
Axiom proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28.
Axiom proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29.
Axiom proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30.
Axiom proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31.
Axiom proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32.
Axiom proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33.
Axiom proof_of_solver_partial_solve_wit_34_pure : solver_partial_solve_wit_34_pure.
Axiom proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34.
Axiom proof_of_solver_partial_solve_wit_35_pure : solver_partial_solve_wit_35_pure.
Axiom proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35.
Axiom proof_of_solver_partial_solve_wit_36_pure : solver_partial_solve_wit_36_pure.
Axiom proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36.
Axiom proof_of_solver_partial_solve_wit_37_pure : solver_partial_solve_wit_37_pure.
Axiom proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37.
Axiom proof_of_solver_partial_solve_wit_38_pure : solver_partial_solve_wit_38_pure.
Axiom proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38.
Axiom proof_of_solver_partial_solve_wit_39_pure : solver_partial_solve_wit_39_pure.
Axiom proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39.

End VC_Correct.
