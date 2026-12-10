From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited ((Z * Z) * Z)),
ALL (comments: (@list ((Z * Z) * Z))),
ALL (comment_sources: (@list Z)),
ALL (comment_targets: (@list Z)),
ALL (comment_kinds: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype
  (fun '((_ as n), ((_ as m), ((_ as comment_u), ((_ as comment_v), ((_ as comment_diff), ((_ as head), ((_ as nxt), ((_ as to), ((_ as wt), ((_ as color), (_ as stack_))))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (m <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1)))) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant)))))) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )))
  (fun '((_ as n), ((_ as m), ((_ as comment_u), ((_ as comment_v), ((_ as comment_diff), ((_ as head), ((_ as nxt), ((_ as to), ((_ as wt), ((_ as color), (_ as stack_))))))))))) retval =>
  (“ (Spec n comments retval ) ”
  &&  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (m <= 500000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))))) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) (v) ((-1)) (hs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) (v) ((-1)) (hs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_5 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  ((( &( "e" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition solver_safety_wit_8 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  ((( &( "e" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  ((( &( "v" ) )) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "u" ) )) # Int  |-> (Znth i comment_sources 0))
  **  ((( &( "e" ) )) # Int  |-> (2 * i ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_targets 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)))) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_targets 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)))) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (v) ((-1)) (cs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (v) ((-1)) (cs)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_23 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  ((( &( "total" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (s <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1 ))) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments )) (PreH16 : (ForwardStarRanges n m hs ns ts ws )) (PreH17 : (ColourValues n cs )) (PreH18 : (ParityRespected comments cs )) (PreH19 : (ColouredClosed comments cs )) (PreH20 : (MaxImpostersOn n comments cs total )) (PreH21 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full color (n + 1 ) cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_27 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  ((( &( "top" ) )) # Int  |->_)
  **  (IntArray.full color (n + 1 ) cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_28 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  ((( &( "top" ) )) # Int  |-> 0)
  **  (IntArray.full color (n + 1 ) cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_29 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (0) (s) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (s) (0) (cs)) )
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition solver_safety_wit_30 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (0) (s) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (s) (0) (cs)) )
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  ((( &( "c1" ) )) # Int  |->_)
  **  ((( &( "c0" ) )) # Int  |-> 0)
  **  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (0) (s) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (s) (0) (cs)) )
  **  ((( &( "top" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_32 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  ((( &( "c0" ) )) # Int  |->_)
  **  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (0) (s) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (s) (0) (cs)) )
  **  ((( &( "top" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_33 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (0 <= top)) (PreH15 : (top <= n)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH20 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH21 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH22 : (ColourValues n before )) (PreH23 : (ParityRespected comments before )) (PreH24 : (ColouredClosed comments before )) (PreH25 : (MaxImpostersOn n comments before total )) (PreH26 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH27 : ((Znth s before 0) = (-1))) (PreH28 : ((Znth s cs 0) <> (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH30 : (ForwardStar n m m hs ns ts ws comments )) (PreH31 : (ForwardStarRanges n m hs ns ts ws )) (PreH32 : (top <> 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (0 <= top)) (PreH15 : (top <= n)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH20 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH21 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH22 : (ColourValues n before )) (PreH23 : (ParityRespected comments before )) (PreH24 : (ColouredClosed comments before )) (PreH25 : (MaxImpostersOn n comments before total )) (PreH26 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH27 : ((Znth s before 0) = (-1))) (PreH28 : ((Znth s cs 0) <> (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH30 : (ForwardStar n m m hs ns ts ws comments )) (PreH31 : (ForwardStarRanges n m hs ns ts ws )) (PreH32 : (top <> 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (0 <= top)) (PreH15 : (top <= n)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH20 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH21 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH22 : (ColourValues n before )) (PreH23 : (ParityRespected comments before )) (PreH24 : (ColouredClosed comments before )) (PreH25 : (MaxImpostersOn n comments before total )) (PreH26 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH27 : ((Znth s before 0) = (-1))) (PreH28 : ((Znth s cs 0) <> (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH30 : (ForwardStar n m m hs ns ts ws comments )) (PreH31 : (ForwardStarRanges n m hs ns ts ws )) (PreH32 : (top <> 0)),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  ((( &( "u" ) )) # Int  |-> (Znth (top - 1 ) ks 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_36 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  ((( &( "u" ) )) # Int  |-> (Znth (top - 1 ) ks 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ ((c0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c0 + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  ((( &( "u" ) )) # Int  |-> (Znth (top - 1 ) ks 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  ((( &( "u" ) )) # Int  |-> (Znth (top - 1 ) ks 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ ((c1 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c1 + 1 )) ”
.

Definition solver_safety_wit_39 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  ((( &( "u" ) )) # Int  |-> (Znth (top - 1 ) ks 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_40 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs 0) = 1)) (PreH17 : (0 <= top)) (PreH18 : (top <= n)) (PreH19 : (0 <= c0)) (PreH20 : (0 <= c1)) (PreH21 : ((c0 + c1 ) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH25 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH27 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH28 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH29 : (ColourValues n before )) (PreH30 : (ParityRespected comments before )) (PreH31 : (ColouredClosed comments before )) (PreH32 : (MaxImpostersOn n comments before total )) (PreH33 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH34 : ((Znth s before 0) = (-1))) (PreH35 : ((Znth s cs 0) <> (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH37 : (ForwardStar n m m hs ns ts ws comments )) (PreH38 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_41 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs 0) = 0)) (PreH17 : (0 <= top)) (PreH18 : (top <= n)) (PreH19 : (0 <= c0)) (PreH20 : (0 <= c1)) (PreH21 : ((c0 + c1 ) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH25 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH27 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH28 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH29 : (ColourValues n before )) (PreH30 : (ParityRespected comments before )) (PreH31 : (ColouredClosed comments before )) (PreH32 : (MaxImpostersOn n comments before total )) (PreH33 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH34 : ((Znth s before 0) = (-1))) (PreH35 : ((Znth s cs 0) <> (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH37 : (ForwardStar n m m hs ns ts ws comments )) (PreH38 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_42 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs 0) = 0)) (PreH17 : (0 <= top)) (PreH18 : (top <= n)) (PreH19 : (0 <= c0)) (PreH20 : (0 <= c1)) (PreH21 : ((c0 + c1 ) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH25 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH27 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH28 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH29 : (ColourValues n before )) (PreH30 : (ParityRespected comments before )) (PreH31 : (ColouredClosed comments before )) (PreH32 : (MaxImpostersOn n comments before total )) (PreH33 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH34 : ((Znth s before 0) = (-1))) (PreH35 : ((Znth s cs 0) <> (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH37 : (ForwardStar n m m hs ns ts ws comments )) (PreH38 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_43 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (1 <= u)) (PreH15 : (u <= n)) (PreH16 : ((Znth u cs 0) = 1)) (PreH17 : (0 <= top)) (PreH18 : (top <= n)) (PreH19 : (0 <= c0)) (PreH20 : (0 <= c1)) (PreH21 : ((c0 + c1 ) <= n)) (PreH22 : ((-1) <= e)) (PreH23 : (e < (2 * m ))) (PreH24 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH25 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH27 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH28 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH29 : (ColourValues n before )) (PreH30 : (ParityRespected comments before )) (PreH31 : (ColouredClosed comments before )) (PreH32 : (MaxImpostersOn n comments before total )) (PreH33 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH34 : ((Znth s before 0) = (-1))) (PreH35 : ((Znth s cs 0) <> (-1))) (PreH36 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH37 : (ForwardStar n m m hs ns ts ws comments )) (PreH38 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 0)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  ((( &( "want" ) )) # Int  |-> (Z.lxor (Znth u cs 0) (Znth e ws 0)))
  **  (IntArray.full to (2 * m ) ts )
  **  ((( &( "v" ) )) # Int  |-> (Znth e ts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_45 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 1)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  ((( &( "want" ) )) # Int  |-> (Z.lxor (Znth u cs 0) (Znth e ws 0)))
  **  (IntArray.full to (2 * m ) ts )
  **  ((( &( "v" ) )) # Int  |-> (Znth e ts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_46 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 0)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  ((( &( "want" ) )) # Int  |-> (Z.lxor (Znth u cs 0) (Znth e ws 0)))
  **  (IntArray.full to (2 * m ) ts )
  **  ((( &( "v" ) )) # Int  |-> (Znth e ts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 0)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  ((( &( "want" ) )) # Int  |-> (Z.lxor (Znth u cs 0) (Znth e ws 0)))
  **  (IntArray.full to (2 * m ) ts )
  **  ((( &( "v" ) )) # Int  |-> (Znth e ts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 1)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  ((( &( "want" ) )) # Int  |-> (Z.lxor (Znth u cs 0) (Znth e ws 0)))
  **  (IntArray.full to (2 * m ) ts )
  **  ((( &( "v" ) )) # Int  |-> (Znth e ts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 1)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  ((( &( "want" ) )) # Int  |-> (Z.lxor (Znth u cs 0) (Znth e ws 0)))
  **  (IntArray.full to (2 * m ) ts )
  **  ((( &( "v" ) )) # Int  |-> (Znth e ts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z) (e: Z) (u: Z) (v: Z) (want: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= n)) (PreH12 : (0 <= c0)) (PreH13 : (0 <= c1)) (PreH14 : ((c0 + c1 ) <= n)) (PreH15 : (0 <= e)) (PreH16 : (e < (2 * m ))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (0 <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "want" ) )) # Int  |-> want)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_51 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z) (e: Z) (u: Z) (v: Z) (want: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= n)) (PreH12 : (0 <= c0)) (PreH13 : (0 <= c1)) (PreH14 : ((c0 + c1 ) <= n)) (PreH15 : (0 <= e)) (PreH16 : (e < (2 * m ))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (0 <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "e" ) )) # Int  |-> e)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "want" ) )) # Int  |-> want)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_52 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((total + c1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + c1 )) ”
.

Definition solver_safety_wit_53 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((total + c0 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + c0 )) ”
.

Definition solver_safety_wit_54 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> (total + c0 ))
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition solver_safety_wit_55 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> (total + c0 ))
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> (total + c1 ))
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> (total + c1 ))
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) >= 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full color (n + 1 ) cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition solver_safety_wit_59 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) >= 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full color (n + 1 ) cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "comment_u" ) )) # Ptr  |-> comment_u)
  **  ((( &( "comment_v" ) )) # Ptr  |-> comment_v)
  **  ((( &( "comment_diff" ) )) # Ptr  |-> comment_diff)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "nxt" ) )) # Ptr  |-> nxt)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "wt" ) )) # Ptr  |-> wt)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "stack_" ) )) # Ptr  |-> stack_)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (m <= 500000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))))) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
|--
  EX (hs: (@list Z))  (ns: (@list Z))  (ts: (@list Z))  (ws: (@list Z))  (cs: (@list Z))  (ks: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant)))))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (hs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ns)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ts)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ws)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (HeadsInitialised hs 1 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (m <= 500000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))))) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))),
  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
|--
  EX (hs: (@list Z))  (ns: (@list Z))  (ts: (@list Z))  (ws: (@list Z))  (cs: (@list Z))  (ks: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant)))))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (hs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ns)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ts)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ws)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (HeadsInitialised hs 1 ) ”
  &&  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
).

Definition solver_entail_wit_2 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) (v) ((-1)) (hs)) )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant)))))) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (hs_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ns_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ts_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ws_2)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (HeadsInitialised hs_2 (v + 1 ) ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  TT && emp 
|--
  “ (HeadsInitialised ((@replace_Znth Z) (v) ((-1)) (hs)) (v + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) ((-1)) (hs)))) = (n + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (HeadsInitialised ((@replace_Znth Z) (v) ((-1)) (hs)) (v + 1 ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (((@Zlength Z) (((@replace_Znth Z) (v) ((-1)) (hs)))) = (n + 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ ((0 < m) -> (((((1 <= (Znth 0 comment_sources 0)) /\ ((Znth 0 comment_sources 0) <= n)) /\ (1 <= (Znth 0 comment_targets 0))) /\ ((Znth 0 comment_targets 0) <= n)) /\ (((Znth 0 comment_kinds 0) = 0) \/ ((Znth 0 comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m 0 hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n 0 hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  TT && emp 
|--
  “ (ForwardStarRanges n 0 hs ns ts ws ) ”
  &&  “ (ForwardStar n m 0 hs ns ts ws comments ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (ForwardStarRanges n 0 hs ns ts ws )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (ForwardStar n m 0 hs ns ts ws comments )
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))
.

Definition solver_entail_wit_4 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_targets 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)))) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (((i + 1 ) < m) -> (((((1 <= (Znth (i + 1 ) comment_sources 0)) /\ ((Znth (i + 1 ) comment_sources 0) <= n)) /\ (1 <= (Znth (i + 1 ) comment_targets 0))) /\ ((Znth (i + 1 ) comment_targets 0) <= n)) /\ (((Znth (i + 1 ) comment_kinds 0) = 0) \/ ((Znth (i + 1 ) comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m (i + 1 ) hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n (i + 1 ) hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  TT && emp 
|--
  “ (ForwardStarRanges n (i + 1 ) ((@replace_Znth Z) ((Znth i comment_targets 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) ) ”
  &&  “ (ForwardStar n m (i + 1 ) ((@replace_Znth Z) ((Znth i comment_targets 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) comments ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (ForwardStarRanges n (i + 1 ) ((@replace_Znth Z) ((Znth i comment_targets 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (ForwardStar n m (i + 1 ) ((@replace_Znth Z) ((Znth i comment_targets 0)) (((2 * i ) + 1 )) (((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) comments )
.

Definition solver_entail_wit_5 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColoursInitialised cs_2 1 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  TT && emp 
|--
  “ (ColoursInitialised cs 1 ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (ColoursInitialised cs 1 )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (ForwardStarRanges n m hs ns ts ws )
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (ForwardStar n m m hs ns ts ws comments )
.

Definition solver_entail_wit_6 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (v) ((-1)) (cs)) )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColoursInitialised cs_2 (v + 1 ) ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  TT && emp 
|--
  “ (ColoursInitialised ((@replace_Znth Z) (v) ((-1)) (cs)) (v + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) ((-1)) (cs)))) = (n + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (ColoursInitialised ((@replace_Znth Z) (v) ((-1)) (cs)) (v + 1 ) )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (((@Zlength Z) (((@replace_Znth Z) (v) ((-1)) (cs)))) = (n + 1 ))
.

Definition solver_entail_wit_7 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (ColourValues n cs_2 ) ”
  &&  “ (ParityRespected comments cs_2 ) ”
  &&  “ (ColouredClosed comments cs_2 ) ”
  &&  “ (MaxImpostersOn n comments cs_2 0 ) ”
  &&  “ forall (v_2 : Z), (((1 <= v_2) /\ (v_2 < 1)) -> ((Znth v_2 cs_2 0) <> (-1))) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  TT && emp 
|--
  “ forall (v_2 : Z), (((1 <= v_2) /\ (v_2 < 1)) -> ((Znth v_2 cs 0) <> (-1))) ”
  &&  “ (MaxImpostersOn n comments cs 0 ) ”
  &&  “ (ColouredClosed comments cs ) ”
  &&  “ (ParityRespected comments cs ) ”
  &&  “ (ColourValues n cs ) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  forall (v_2 : Z), (((1 <= v_2) /\ (v_2 < 1)) -> ((Znth v_2 cs 0) <> (-1)))
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (MaxImpostersOn n comments cs 0 )
.

Definition solver_entail_wit_7_split_goal_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (ColouredClosed comments cs )
.

Definition solver_entail_wit_7_split_goal_4 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (ParityRespected comments cs )
.

Definition solver_entail_wit_7_split_goal_5 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (ColourValues n cs )
.

Definition solver_entail_wit_8 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (0) (s) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (s) (0) (cs)) )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 0 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (0 + 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before cs_2 finished ((@sublist Z) (0) ((0 + 1 )) (ks_2)) 0 0 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  TT && emp 
|--
  EX (before: (@list Z))  (finished: (@list Z)) ,
  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 0 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (0 + 1 ))) -> ((1 <= (Znth j ((@replace_Znth Z) (0) (s) (ks)) 0)) /\ ((Znth j ((@replace_Znth Z) (0) (s) (ks)) 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (0) (s) (ks)))) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s ((@replace_Znth Z) (s) (0) (cs)) 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before ((@replace_Znth Z) (s) (0) (cs)) finished ((@sublist Z) (0) ((0 + 1 )) (((@replace_Znth Z) (0) (s) (ks)))) 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_9_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= (Znth (top - 1 ) ks 0)) ”
  &&  “ ((Znth (top - 1 ) ks 0) <= n) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) cs_2 0) = 0) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= n) ”
  &&  “ (0 <= (c0 + 1 )) ”
  &&  “ (0 <= c1) ”
  &&  “ (((c0 + 1 ) + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth (Znth (top - 1 ) ks 0) hs 0)) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) hs 0) < (2 * m )) ”
  &&  “ (((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0)) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) <= n)) /\ (((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 0) \/ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0))) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) cs_2 0) < 0)) -> ((top - 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top - 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top - 1 )) (ks_2)) (Znth (top - 1 ) ks 0) (Znth (Znth (top - 1 ) ks 0) hs 0) (c0 + 1 ) c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
  ||
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= (Znth (top - 1 ) ks 0)) ”
  &&  “ ((Znth (top - 1 ) ks 0) <= n) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) cs_2 0) = 1) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= n) ”
  &&  “ (0 <= (c0 + 1 )) ”
  &&  “ (0 <= c1) ”
  &&  “ (((c0 + 1 ) + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth (Znth (top - 1 ) ks 0) hs 0)) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) hs 0) < (2 * m )) ”
  &&  “ (((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0)) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) <= n)) /\ (((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 0) \/ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0))) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) cs_2 0) < 0)) -> ((top - 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top - 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top - 1 )) (ks_2)) (Znth (top - 1 ) ks 0) (Znth (Znth (top - 1 ) ks 0) hs 0) (c0 + 1 ) c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
.

Definition solver_entail_wit_9_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= (Znth (top - 1 ) ks 0)) ”
  &&  “ ((Znth (top - 1 ) ks 0) <= n) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) cs_2 0) = 0) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= (c1 + 1 )) ”
  &&  “ ((c0 + (c1 + 1 ) ) <= n) ”
  &&  “ ((-1) <= (Znth (Znth (top - 1 ) ks 0) hs 0)) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) hs 0) < (2 * m )) ”
  &&  “ (((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0)) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) <= n)) /\ (((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 0) \/ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0))) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) cs_2 0) < 0)) -> ((top - 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top - 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top - 1 )) (ks_2)) (Znth (top - 1 ) ks 0) (Znth (Znth (top - 1 ) ks 0) hs 0) c0 (c1 + 1 ) ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
  ||
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= (Znth (top - 1 ) ks 0)) ”
  &&  “ ((Znth (top - 1 ) ks 0) <= n) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) cs_2 0) = 1) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= (c1 + 1 )) ”
  &&  “ ((c0 + (c1 + 1 ) ) <= n) ”
  &&  “ ((-1) <= (Znth (Znth (top - 1 ) ks 0) hs 0)) ”
  &&  “ ((Znth (Znth (top - 1 ) ks 0) hs 0) < (2 * m )) ”
  &&  “ (((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) -> (((((1 <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0)) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) <= n)) /\ (((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 0) \/ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0))) /\ ((Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth (Znth (top - 1 ) ks 0) hs 0) <> (-1)) /\ ((Znth (Znth (Znth (Znth (top - 1 ) ks 0) hs 0) ts_2 0) cs_2 0) < 0)) -> ((top - 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top - 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top - 1 )) (ks_2)) (Znth (top - 1 ) ks 0) (Znth (Znth (top - 1 ) ks 0) hs 0) c0 (c1 + 1 ) ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
.

Definition solver_entail_wit_10_1 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 0)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ (0 <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (1 <= (Znth e ts 0)) ”
  &&  “ ((Znth e ts 0) <= n) ”
  &&  “ (0 <= (Z.lxor (Znth u cs 0) (Znth e ws 0))) ”
  &&  “ ((Z.lxor (Znth u cs 0) (Znth e ws 0)) <= 1) ”
  &&  “ (Spec n comments (-1) ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 0)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  TT && emp 
|--
  “ (Spec n comments (-1) ) ”
  &&  “ ((Z.lxor 0 (Znth e ws 0)) <= 1) ”
  &&  “ (0 <= (Z.lxor 0 (Znth e ws 0))) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 0)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (Spec n comments (-1) )
.

Definition solver_entail_wit_10_1_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 0)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  ((Z.lxor 0 (Znth e ws 0)) <= 1)
.

Definition solver_entail_wit_10_1_split_goal_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 0)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (0 <= (Z.lxor 0 (Znth e ws 0)))
.

Definition solver_entail_wit_10_2 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 1)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ (0 <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (1 <= (Znth e ts 0)) ”
  &&  “ ((Znth e ts 0) <= n) ”
  &&  “ (0 <= (Z.lxor (Znth u cs 0) (Znth e ws 0))) ”
  &&  “ ((Z.lxor (Znth u cs 0) (Znth e ws 0)) <= 1) ”
  &&  “ (Spec n comments (-1) ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 1)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  TT && emp 
|--
  “ (Spec n comments (-1) ) ”
  &&  “ ((Z.lxor 1 (Znth e ws 0)) <= 1) ”
  &&  “ (0 <= (Z.lxor 1 (Znth e ws 0))) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 1)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (Spec n comments (-1) )
.

Definition solver_entail_wit_10_2_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 1)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  ((Z.lxor 1 (Znth e ws 0)) <= 1)
.

Definition solver_entail_wit_10_2_split_goal_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) <> (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 1)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (0 <= (Z.lxor 1 (Znth e ws 0)))
.

Definition solver_entail_wit_11_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 0)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
|--
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 0) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> ((top + 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top + 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top + 1 )) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
  ||
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 1) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> ((top + 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top + 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top + 1 )) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
.

Definition solver_entail_wit_11_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 1)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
|--
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 0) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> ((top + 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top + 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top + 1 )) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
  ||
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 1) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> ((top + 1 ) < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (top + 1 ))) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) ((top + 1 )) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
.

Definition solver_entail_wit_11_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) = (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 0)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) (top) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
  ||
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) (top) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
.

Definition solver_entail_wit_11_4 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) = (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 1)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) (top) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
  ||
  (EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs_2 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= (Znth e ns 0)) ”
  &&  “ ((Znth e ns 0) < (2 * m )) ”
  &&  “ (((Znth e ns 0) <> (-1)) -> (((((1 <= (Znth (Znth e ns 0) ts_2 0)) /\ ((Znth (Znth e ns 0) ts_2 0) <= n)) /\ (((Znth (Znth e ns 0) ws_2 0) = 0) \/ ((Znth (Znth e ns 0) ws_2 0) = 1))) /\ ((-1) <= (Znth (Znth e ns 0) ns_2 0))) /\ ((Znth (Znth e ns 0) ns_2 0) < (2 * m )))) ”
  &&  “ ((((Znth e ns 0) <> (-1)) /\ ((Znth (Znth (Znth e ns 0) ts_2 0) cs_2 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns_2 before_2 cs_2 finished_2 ((@sublist Z) (0) (top) (ks_2)) u (Znth e ns 0) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 ))
.

Definition solver_entail_wit_12_1 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 0)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before_2 cs_2 finished_2 ((@sublist Z) (0) (top) (ks_2)) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 0)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  TT && emp 
|--
  EX (before_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before_2 cs finished_2 ((@sublist Z) (0) (top) (ks)) c0 c1 ) ”
  &&  emp
).

Definition solver_entail_wit_12_2 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 1)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks_2 0)) /\ ((Znth j ks_2 0) <= n))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before_2 cs_2 finished_2 ((@sublist Z) (0) (top) (ks_2)) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e = (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 1)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  TT && emp 
|--
  EX (before_2: (@list Z))  (finished_2: (@list Z)) ,
  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before_2 cs finished_2 ((@sublist Z) (0) (top) (ks)) c0 c1 ) ”
  &&  emp
).

Definition solver_entail_wit_13 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (0 <= top)) (PreH15 : (top <= n)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH20 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH21 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH22 : (ColourValues n before )) (PreH23 : (ParityRespected comments before )) (PreH24 : (ColouredClosed comments before )) (PreH25 : (MaxImpostersOn n comments before total )) (PreH26 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH27 : ((Znth s before 0) = (-1))) (PreH28 : ((Znth s cs 0) <> (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH30 : (ForwardStar n m m hs ns ts ws comments )) (PreH31 : (ForwardStarRanges n m hs ns ts ws )) (PreH32 : (top = 0)),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (before_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z))  (vertices: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (top = 0) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ ((Znth s cs_2 0) <> (-1)) ”
  &&  “ (ComponentCompleteStrong n comments before_2 cs_2 vertices c0 c1 ) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (0 <= top)) (PreH15 : (top <= n)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH20 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH21 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH22 : (ColourValues n before )) (PreH23 : (ParityRespected comments before )) (PreH24 : (ColouredClosed comments before )) (PreH25 : (MaxImpostersOn n comments before total )) (PreH26 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH27 : ((Znth s before 0) = (-1))) (PreH28 : ((Znth s cs 0) <> (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH30 : (ForwardStar n m m hs ns ts ws comments )) (PreH31 : (ForwardStarRanges n m hs ns ts ws )) (PreH32 : (top = 0)),
  TT && emp 
|--
  EX (before_2: (@list Z))  (vertices: (@list Z)) ,
  “ (((@Zlength Z) (before_2)) = (n + 1 )) ”
  &&  “ (ColourValues n before_2 ) ”
  &&  “ (ParityRespected comments before_2 ) ”
  &&  “ (ColouredClosed comments before_2 ) ”
  &&  “ (MaxImpostersOn n comments before_2 total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before_2 0) <> (-1))) ”
  &&  “ ((Znth s before_2 0) = (-1)) ”
  &&  “ (ComponentCompleteStrong n comments before_2 cs vertices c0 c1 ) ”
  &&  emp
).

Definition solver_entail_wit_14_1 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (total + c0 )) ”
  &&  “ ((total + c0 ) <= n) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (ColourValues n cs_2 ) ”
  &&  “ (ParityRespected comments cs_2 ) ”
  &&  “ (ColouredClosed comments cs_2 ) ”
  &&  “ (MaxImpostersOn n comments cs_2 (total + c0 ) ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < (s + 1 ))) -> ((Znth v cs_2 0) <> (-1))) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  TT && emp 
|--
  “ forall (v : Z), (((1 <= v) /\ (v < (s + 1 ))) -> ((Znth v cs 0) <> (-1))) ”
  &&  “ (MaxImpostersOn n comments cs (total + c0 ) ) ”
  &&  “ (ColouredClosed comments cs ) ”
  &&  “ (ParityRespected comments cs ) ”
  &&  “ (ColourValues n cs ) ”
  &&  “ ((total + c0 ) <= n) ”
  &&  emp
).

Definition solver_entail_wit_14_1_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  forall (v : Z), (((1 <= v) /\ (v < (s + 1 ))) -> ((Znth v cs 0) <> (-1)))
.

Definition solver_entail_wit_14_1_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (MaxImpostersOn n comments cs (total + c0 ) )
.

Definition solver_entail_wit_14_1_split_goal_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (ColouredClosed comments cs )
.

Definition solver_entail_wit_14_1_split_goal_4 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (ParityRespected comments cs )
.

Definition solver_entail_wit_14_1_split_goal_5 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (ColourValues n cs )
.

Definition solver_entail_wit_14_1_split_goal_6 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 > c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((total + c0 ) <= n)
.

Definition solver_entail_wit_14_2 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (total + c1 )) ”
  &&  “ ((total + c1 ) <= n) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (ColourValues n cs_2 ) ”
  &&  “ (ParityRespected comments cs_2 ) ”
  &&  “ (ColouredClosed comments cs_2 ) ”
  &&  “ (MaxImpostersOn n comments cs_2 (total + c1 ) ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < (s + 1 ))) -> ((Znth v cs_2 0) <> (-1))) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  TT && emp 
|--
  “ forall (v : Z), (((1 <= v) /\ (v < (s + 1 ))) -> ((Znth v cs 0) <> (-1))) ”
  &&  “ (MaxImpostersOn n comments cs (total + c1 ) ) ”
  &&  “ (ColouredClosed comments cs ) ”
  &&  “ (ParityRespected comments cs ) ”
  &&  “ (ColourValues n cs ) ”
  &&  “ ((total + c1 ) <= n) ”
  &&  emp
).

Definition solver_entail_wit_14_2_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  forall (v : Z), (((1 <= v) /\ (v < (s + 1 ))) -> ((Znth v cs 0) <> (-1)))
.

Definition solver_entail_wit_14_2_split_goal_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (MaxImpostersOn n comments cs (total + c1 ) )
.

Definition solver_entail_wit_14_2_split_goal_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (ColouredClosed comments cs )
.

Definition solver_entail_wit_14_2_split_goal_4 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (ParityRespected comments cs )
.

Definition solver_entail_wit_14_2_split_goal_5 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  (ColourValues n cs )
.

Definition solver_entail_wit_14_2_split_goal_6 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (vertices: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (c0 <= c1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (top = 0)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH20 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH21 : (ColourValues n before )) (PreH22 : (ParityRespected comments before )) (PreH23 : (ColouredClosed comments before )) (PreH24 : (MaxImpostersOn n comments before total )) (PreH25 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH26 : ((Znth s before 0) = (-1))) (PreH27 : ((Znth s cs 0) <> (-1))) (PreH28 : (ComponentCompleteStrong n comments before cs vertices c0 c1 )) (PreH29 : (ForwardStar n m m hs ns ts ws comments )) (PreH30 : (ForwardStarRanges n m hs ns ts ws )),
  ((total + c1 ) <= n)
.

Definition solver_entail_wit_14_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) >= 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (ForwardStar n m m hs_2 ns_2 ts_2 ws_2 comments ) ”
  &&  “ (ForwardStarRanges n m hs_2 ns_2 ts_2 ws_2 ) ”
  &&  “ (ColourValues n cs_2 ) ”
  &&  “ (ParityRespected comments cs_2 ) ”
  &&  “ (ColouredClosed comments cs_2 ) ”
  &&  “ (MaxImpostersOn n comments cs_2 total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < (s + 1 ))) -> ((Znth v cs_2 0) <> (-1))) ”
  &&  “ (((@Zlength Z) (ks_2)) = (n + 1 )) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
.

Definition solver_entail_wit_15 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (s > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1 ))) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments )) (PreH16 : (ForwardStarRanges n m hs ns ts ws )) (PreH17 : (ColourValues n cs )) (PreH18 : (ParityRespected comments cs )) (PreH19 : (ColouredClosed comments cs )) (PreH20 : (MaxImpostersOn n comments cs total )) (PreH21 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  EX (hs_2: (@list Z))  (ns_2: (@list Z))  (ts_2: (@list Z))  (ws_2: (@list Z))  (cs_2: (@list Z))  (ks_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (Spec n comments total ) ”
  &&  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs_2 )
  **  (IntArray.full nxt (2 * m ) ns_2 )
  **  (IntArray.full to (2 * m ) ts_2 )
  **  (IntArray.full wt (2 * m ) ws_2 )
  **  (IntArray.full color (n + 1 ) cs_2 )
  **  (IntArray.full stack_ (n + 1 ) ks_2 )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (s > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1 ))) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments )) (PreH16 : (ForwardStarRanges n m hs ns ts ws )) (PreH17 : (ColourValues n cs )) (PreH18 : (ParityRespected comments cs )) (PreH19 : (ColouredClosed comments cs )) (PreH20 : (MaxImpostersOn n comments cs total )) (PreH21 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))),
  TT && emp 
|--
  “ (Spec n comments total ) ”
  &&  emp
).

Definition solver_entail_wit_15_split_goal_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (s > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1 ))) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments )) (PreH16 : (ForwardStarRanges n m hs ns ts ws )) (PreH17 : (ColourValues n cs )) (PreH18 : (ParityRespected comments cs )) (PreH19 : (ColouredClosed comments cs )) (PreH20 : (MaxImpostersOn n comments cs total )) (PreH21 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (Spec n comments total )
.

Definition solver_return_wit_1 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (total: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (0 <= total)) (PreH7 : (total <= n)) (PreH8 : (Spec n comments total )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (Spec n comments total ) ”
  &&  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (total: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (0 <= total)) (PreH7 : (total <= n)) (PreH8 : (Spec n comments total )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
).

Definition solver_return_wit_1_split_goal_spatial :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (total: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (0 <= total)) (PreH7 : (total <= n)) (PreH8 : (Spec n comments total )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
.

Definition solver_return_wit_2 :=
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z) (e: Z) (u: Z) (v: Z) (want: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= n)) (PreH12 : (0 <= c0)) (PreH13 : (0 <= c1)) (PreH14 : ((c0 + c1 ) <= n)) (PreH15 : (0 <= e)) (PreH16 : (e < (2 * m ))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (0 <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1) )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (Spec n comments (-1) ) ”
  &&  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
) \/
(
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z) (e: Z) (u: Z) (v: Z) (want: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= n)) (PreH12 : (0 <= c0)) (PreH13 : (0 <= c1)) (PreH14 : ((c0 + c1 ) <= n)) (PreH15 : (0 <= e)) (PreH16 : (e < (2 * m ))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (0 <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1) )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
).

Definition solver_return_wit_2_split_goal_spatial :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z) (e: Z) (u: Z) (v: Z) (want: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (1 <= s)) (PreH7 : (s <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= n)) (PreH12 : (0 <= c0)) (PreH13 : (0 <= c1)) (PreH14 : ((c0 + c1 ) <= n)) (PreH15 : (0 <= e)) (PreH16 : (e < (2 * m ))) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : (1 <= v)) (PreH20 : (v <= n)) (PreH21 : (0 <= want)) (PreH22 : (want <= 1)) (PreH23 : (Spec n comments (-1) )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  (IntArray.full_shape comment_u m )
  **  (IntArray.full_shape comment_v m )
  **  (IntArray.full_shape comment_diff m )
  **  (IntArray.full_shape head (n + 1 ) )
  **  (IntArray.full_shape nxt (2 * m ) )
  **  (IntArray.full_shape to (2 * m ) )
  **  (IntArray.full_shape wt (2 * m ) )
  **  (IntArray.full_shape color (n + 1 ) )
  **  (IntArray.full_shape stack_ (n + 1 ) )
.

Definition solver_partial_solve_wit_1 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (((@Zlength Z) (hs)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (ns)) = (2 * m ))) (PreH15 : (((@Zlength Z) (ts)) = (2 * m ))) (PreH16 : (((@Zlength Z) (ws)) = (2 * m ))) (PreH17 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH18 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH19 : (HeadsInitialised hs v )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <= n)) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))) <> ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 0) \/ (((@snd (Z * Z) Z) ((Znth i comments inhabitant))) = 1))) /\ ((Znth i comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i comments inhabitant))))))) /\ ((Znth i comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth i comments inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (hs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ns)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ts)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (ws)) = (2 * m )) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (HeadsInitialised hs v ) ”
  &&  (((head + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i head v 0 (n + 1 ) hs )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_2 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((comment_v + (i * sizeof(INT)))) # Int  |-> (Znth i comment_targets 0))
  **  (IntArray.missing_i comment_v i 0 m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_3 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((comment_u + (i * sizeof(INT)))) # Int  |-> (Znth i comment_sources 0))
  **  (IntArray.missing_i comment_u i 0 m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_4 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((to + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i to (2 * i ) 0 (2 * m ) ts )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_5 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((comment_diff + (i * sizeof(INT)))) # Int  |-> (Znth i comment_kinds 0))
  **  (IntArray.missing_i comment_diff i 0 m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_6 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((wt + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i wt (2 * i ) 0 (2 * m ) ws )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_7 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((head + ((Znth i comment_sources 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i comment_sources 0) hs 0))
  **  (IntArray.missing_i head (Znth i comment_sources 0) 0 (n + 1 ) hs )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_8 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((nxt + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nxt (2 * i ) 0 (2 * m ) ns )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_9 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((head + ((Znth i comment_sources 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i head (Znth i comment_sources 0) 0 (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_10 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((to + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i to ((2 * i ) + 1 ) 0 (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_11 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((comment_diff + (i * sizeof(INT)))) # Int  |-> (Znth i comment_kinds 0))
  **  (IntArray.missing_i comment_diff i 0 m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_12 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((wt + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i wt ((2 * i ) + 1 ) 0 (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_13 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((head + ((Znth i comment_targets 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0))
  **  (IntArray.missing_i head (Znth i comment_targets 0) 0 (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_14 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((nxt + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nxt ((2 * i ) + 1 ) 0 (2 * m ) ((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_15 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1))))) (PreH14 : (ForwardStar n m i hs ns ts ws comments )) (PreH15 : (ForwardStarRanges n i hs ns ts ws )) (PreH16 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH17 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) )
  **  (IntArray.full head (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ ((i < m) -> (((((1 <= (Znth i comment_sources 0)) /\ ((Znth i comment_sources 0) <= n)) /\ (1 <= (Znth i comment_targets 0))) /\ ((Znth i comment_targets 0) <= n)) /\ (((Znth i comment_kinds 0) = 0) \/ ((Znth i comment_kinds 0) = 1)))) ”
  &&  “ (ForwardStar n m i hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n i hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((head + ((Znth i comment_targets 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i head (Znth i comment_targets 0) 0 (n + 1 ) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) )
  **  (IntArray.full nxt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth (Znth i comment_targets 0) ((@replace_Znth Z) ((Znth i comment_sources 0)) ((2 * i )) (hs)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (Znth i comment_sources 0) hs 0)) (ns)))) )
  **  (IntArray.full wt (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_kinds 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_kinds 0)) (ws)))) )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full to (2 * m ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth i comment_sources 0)) (((@replace_Znth Z) ((2 * i )) ((Znth i comment_targets 0)) (ts)))) )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_16 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (v: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= v)) (PreH12 : (v <= (n + 1 ))) (PreH13 : (ForwardStar n m m hs ns ts ws comments )) (PreH14 : (ForwardStarRanges n m hs ns ts ws )) (PreH15 : (((@Zlength Z) (cs)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH17 : (ColoursInitialised cs v )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (((@Zlength Z) (cs)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColoursInitialised cs v ) ”
  &&  (((color + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i color v 0 (n + 1 ) cs )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_17 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (s <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= (n + 1 ))) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (ForwardStar n m m hs ns ts ws comments )) (PreH16 : (ForwardStarRanges n m hs ns ts ws )) (PreH17 : (ColourValues n cs )) (PreH18 : (ParityRespected comments cs )) (PreH19 : (ColouredClosed comments cs )) (PreH20 : (MaxImpostersOn n comments cs total )) (PreH21 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (s <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= (n + 1 )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (ColourValues n cs ) ”
  &&  “ (ParityRespected comments cs ) ”
  &&  “ (ColouredClosed comments cs ) ”
  &&  “ (MaxImpostersOn n comments cs total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1))) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((color + (s * sizeof(INT)))) # Int  |-> (Znth s cs 0))
  **  (IntArray.missing_i color s 0 (n + 1 ) cs )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_18 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth s cs 0) < 0) ”
  &&  “ (s <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= (n + 1 )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (ColourValues n cs ) ”
  &&  “ (ParityRespected comments cs ) ”
  &&  “ (ColouredClosed comments cs ) ”
  &&  “ (MaxImpostersOn n comments cs total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1))) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((color + (s * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i color s 0 (n + 1 ) cs )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_19 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (s: Z) (total: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth s cs 0) < 0)) (PreH2 : (s <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= (n + 1 ))) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (ForwardStar n m m hs ns ts ws comments )) (PreH17 : (ForwardStarRanges n m hs ns ts ws )) (PreH18 : (ColourValues n cs )) (PreH19 : (ParityRespected comments cs )) (PreH20 : (ColouredClosed comments cs )) (PreH21 : (MaxImpostersOn n comments cs total )) (PreH22 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1)))) (PreH23 : (((@Zlength Z) (ks)) = (n + 1 ))),
  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (s) (0) (cs)) )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth s cs 0) < 0) ”
  &&  “ (s <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= (n + 1 )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (ColourValues n cs ) ”
  &&  “ (ParityRespected comments cs ) ”
  &&  “ (ColouredClosed comments cs ) ”
  &&  “ (MaxImpostersOn n comments cs total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v cs 0) <> (-1))) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  (((stack_ + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ 0 0 (n + 1 ) ks )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) (s) (0) (cs)) )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
.

Definition solver_partial_solve_wit_20 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (0 <= top)) (PreH15 : (top <= n)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH20 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH21 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH22 : (ColourValues n before )) (PreH23 : (ParityRespected comments before )) (PreH24 : (ColouredClosed comments before )) (PreH25 : (MaxImpostersOn n comments before total )) (PreH26 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH27 : ((Znth s before 0) = (-1))) (PreH28 : ((Znth s cs 0) <> (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH30 : (ForwardStar n m m hs ns ts ws comments )) (PreH31 : (ForwardStarRanges n m hs ns ts ws )) (PreH32 : (top <> 0)),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (top <> 0) ”
  &&  (((stack_ + ((top - 1 ) * sizeof(INT)))) # Int  |-> (Znth (top - 1 ) ks 0))
  **  (IntArray.missing_i stack_ (top - 1 ) 0 (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
.

Definition solver_partial_solve_wit_21 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 500000)) (PreH5 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH6 : (((@Zlength Z) (comment_sources)) = m)) (PreH7 : (((@Zlength Z) (comment_targets)) = m)) (PreH8 : (((@Zlength Z) (comment_kinds)) = m)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH10 : (1 <= s)) (PreH11 : (s <= n)) (PreH12 : (0 <= total)) (PreH13 : (total <= n)) (PreH14 : (0 <= top)) (PreH15 : (top <= n)) (PreH16 : (0 <= c0)) (PreH17 : (0 <= c1)) (PreH18 : ((c0 + c1 ) <= n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH20 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH21 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH22 : (ColourValues n before )) (PreH23 : (ParityRespected comments before )) (PreH24 : (ColouredClosed comments before )) (PreH25 : (MaxImpostersOn n comments before total )) (PreH26 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH27 : ((Znth s before 0) = (-1))) (PreH28 : ((Znth s cs 0) <> (-1))) (PreH29 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH30 : (ForwardStar n m m hs ns ts ws comments )) (PreH31 : (ForwardStarRanges n m hs ns ts ws )) (PreH32 : (top <> 0)),
  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (top <> 0) ”
  &&  (((color + ((Znth (top - 1 ) ks 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (top - 1 ) ks 0) cs 0))
  **  (IntArray.missing_i color (Znth (top - 1 ) ks 0) 0 (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
.

Definition solver_partial_solve_wit_22 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ ((Znth (Znth (top - 1 ) ks 0) cs 0) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (top <> 0) ”
  &&  (((head + ((Znth (top - 1 ) ks 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (top - 1 ) ks 0) hs 0))
  **  (IntArray.missing_i head (Znth (top - 1 ) ks 0) 0 (n + 1 ) hs )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
.

Definition solver_partial_solve_wit_23 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (top: Z) (c0: Z) (c1: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth (top - 1 ) ks 0) cs 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (0 <= top)) (PreH16 : (top <= n)) (PreH17 : (0 <= c0)) (PreH18 : (0 <= c1)) (PreH19 : ((c0 + c1 ) <= n)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH21 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH22 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH23 : (ColourValues n before )) (PreH24 : (ParityRespected comments before )) (PreH25 : (ColouredClosed comments before )) (PreH26 : (MaxImpostersOn n comments before total )) (PreH27 : forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1)))) (PreH28 : ((Znth s before 0) = (-1))) (PreH29 : ((Znth s cs 0) <> (-1))) (PreH30 : (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 )) (PreH31 : (ForwardStar n m m hs ns ts ws comments )) (PreH32 : (ForwardStarRanges n m hs ns ts ws )) (PreH33 : (top <> 0)),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
|--
  “ ((Znth (Znth (top - 1 ) ks 0) cs 0) <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < s)) -> ((Znth v before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentFrontierStrong n comments before cs finished ((@sublist Z) (0) (top) (ks)) c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  “ (top <> 0) ”
  &&  (((head + ((Znth (top - 1 ) ks 0) * sizeof(INT)))) # Int  |-> (Znth (Znth (top - 1 ) ks 0) hs 0))
  **  (IntArray.missing_i head (Znth (top - 1 ) ks 0) 0 (n + 1 ) hs )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
.

Definition solver_partial_solve_wit_24 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 0)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + (u * sizeof(INT)))) # Int  |-> (Znth u cs 0))
  **  (IntArray.missing_i color u 0 (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_25 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 0)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((wt + (e * sizeof(INT)))) # Int  |-> (Znth e ws 0))
  **  (IntArray.missing_i wt e 0 (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_26 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 1)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + (u * sizeof(INT)))) # Int  |-> (Znth u cs 0))
  **  (IntArray.missing_i color u 0 (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_27 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 1)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((wt + (e * sizeof(INT)))) # Int  |-> (Znth e ws 0))
  **  (IntArray.missing_i wt e 0 (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_28 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 0)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((to + (e * sizeof(INT)))) # Int  |-> (Znth e ts 0))
  **  (IntArray.missing_i to e 0 (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_29 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 1)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((to + (e * sizeof(INT)))) # Int  |-> (Znth e ts 0))
  **  (IntArray.missing_i to e 0 (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_30 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 0)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + ((Znth e ts 0) * sizeof(INT)))) # Int  |-> (Znth (Znth e ts 0) cs 0))
  **  (IntArray.missing_i color (Znth e ts 0) 0 (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_31 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (e <> (-1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 500000)) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH7 : (((@Zlength Z) (comment_sources)) = m)) (PreH8 : (((@Zlength Z) (comment_targets)) = m)) (PreH9 : (((@Zlength Z) (comment_kinds)) = m)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH11 : (1 <= s)) (PreH12 : (s <= n)) (PreH13 : (0 <= total)) (PreH14 : (total <= n)) (PreH15 : (1 <= u)) (PreH16 : (u <= n)) (PreH17 : ((Znth u cs 0) = 1)) (PreH18 : (0 <= top)) (PreH19 : (top <= n)) (PreH20 : (0 <= c0)) (PreH21 : (0 <= c1)) (PreH22 : ((c0 + c1 ) <= n)) (PreH23 : ((-1) <= e)) (PreH24 : (e < (2 * m ))) (PreH25 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH26 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH28 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH29 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH30 : (ColourValues n before )) (PreH31 : (ParityRespected comments before )) (PreH32 : (ColouredClosed comments before )) (PreH33 : (MaxImpostersOn n comments before total )) (PreH34 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH35 : ((Znth s before 0) = (-1))) (PreH36 : ((Znth s cs 0) <> (-1))) (PreH37 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH38 : (ForwardStar n m m hs ns ts ws comments )) (PreH39 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + ((Znth e ts 0) * sizeof(INT)))) # Int  |-> (Znth (Znth e ts 0) cs 0))
  **  (IntArray.missing_i color (Znth e ts 0) 0 (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_32 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 0)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + ((Znth e ts 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i color (Znth e ts 0) 0 (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_33 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 1)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + ((Znth e ts 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i color (Znth e ts 0) 0 (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_34 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 0)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((stack_ + (top * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ top 0 (n + 1 ) ks )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
.

Definition solver_partial_solve_wit_35 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 1)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((stack_ + (top * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ top 0 (n + 1 ) ks )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
.

Definition solver_partial_solve_wit_36 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 0)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) >= 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + ((Znth e ts 0) * sizeof(INT)))) # Int  |-> (Znth (Znth e ts 0) cs 0))
  **  (IntArray.missing_i color (Znth e ts 0) 0 (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_37 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 1)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) >= 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((color + ((Znth e ts 0) * sizeof(INT)))) # Int  |-> (Znth (Znth e ts 0) cs 0))
  **  (IntArray.missing_i color (Znth e ts 0) 0 (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_38 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 0)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
|--
  “ ((Znth (Znth e ts 0) cs 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int  |-> (Znth e ns 0))
  **  (IntArray.missing_i nxt e 0 (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
.

Definition solver_partial_solve_wit_39 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) < 0)) (PreH2 : (e <> (-1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 500000)) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH8 : (((@Zlength Z) (comment_sources)) = m)) (PreH9 : (((@Zlength Z) (comment_targets)) = m)) (PreH10 : (((@Zlength Z) (comment_kinds)) = m)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH12 : (1 <= s)) (PreH13 : (s <= n)) (PreH14 : (0 <= total)) (PreH15 : (total <= n)) (PreH16 : (1 <= u)) (PreH17 : (u <= n)) (PreH18 : ((Znth u cs 0) = 1)) (PreH19 : (0 <= top)) (PreH20 : (top <= n)) (PreH21 : (0 <= c0)) (PreH22 : (0 <= c1)) (PreH23 : ((c0 + c1 ) <= n)) (PreH24 : ((-1) <= e)) (PreH25 : (e < (2 * m ))) (PreH26 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH27 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH29 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH30 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH31 : (ColourValues n before )) (PreH32 : (ParityRespected comments before )) (PreH33 : (ColouredClosed comments before )) (PreH34 : (MaxImpostersOn n comments before total )) (PreH35 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH36 : ((Znth s before 0) = (-1))) (PreH37 : ((Znth s cs 0) <> (-1))) (PreH38 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH39 : (ForwardStar n m m hs ns ts ws comments )) (PreH40 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
|--
  “ ((Znth (Znth e ts 0) cs 0) < 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int  |-> (Znth e ns 0))
  **  (IntArray.missing_i nxt e 0 (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ((@replace_Znth Z) (top) ((Znth e ts 0)) (ks)) )
  **  (IntArray.full color (n + 1 ) ((@replace_Znth Z) ((Znth e ts 0)) ((Z.lxor (Znth u cs 0) (Znth e ws 0))) (cs)) )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
.

Definition solver_partial_solve_wit_40 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) = (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 0)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) = (Z.lxor (Znth u cs 0) (Znth e ws 0))) ”
  &&  “ ((Znth (Znth e ts 0) cs 0) >= 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 0) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int  |-> (Znth e ns 0))
  **  (IntArray.missing_i nxt e 0 (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Definition solver_partial_solve_wit_41 :=
forall (comments: (@list ((Z * Z) * Z))) (comment_sources: (@list Z)) (comment_targets: (@list Z)) (comment_kinds: (@list Z)) (n: Z) (m: Z) (comment_u: Z) (comment_v: Z) (comment_diff: Z) (head: Z) (nxt: Z) (to: Z) (wt: Z) (color: Z) (stack_: Z) (hs: (@list Z)) (ns: (@list Z)) (ts: (@list Z)) (ws: (@list Z)) (before: (@list Z)) (cs: (@list Z)) (ks: (@list Z)) (finished: (@list Z)) (s: Z) (total: Z) (u: Z) (top: Z) (c0: Z) (c1: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((Znth (Znth e ts 0) cs 0) = (Z.lxor (Znth u cs 0) (Znth e ws 0)))) (PreH2 : ((Znth (Znth e ts 0) cs 0) >= 0)) (PreH3 : (e <> (-1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 500000)) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (comments)))) (PreH9 : (((@Zlength Z) (comment_sources)) = m)) (PreH10 : (((@Zlength Z) (comment_targets)) = m)) (PreH11 : (((@Zlength Z) (comment_kinds)) = m)) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant))))))) (PreH13 : (1 <= s)) (PreH14 : (s <= n)) (PreH15 : (0 <= total)) (PreH16 : (total <= n)) (PreH17 : (1 <= u)) (PreH18 : (u <= n)) (PreH19 : ((Znth u cs 0) = 1)) (PreH20 : (0 <= top)) (PreH21 : (top <= n)) (PreH22 : (0 <= c0)) (PreH23 : (0 <= c1)) (PreH24 : ((c0 + c1 ) <= n)) (PreH25 : ((-1) <= e)) (PreH26 : (e < (2 * m ))) (PreH27 : ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m ))))) (PreH28 : (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n)))) (PreH30 : (((@Zlength Z) (before)) = (n + 1 ))) (PreH31 : (((@Zlength Z) (ks)) = (n + 1 ))) (PreH32 : (ColourValues n before )) (PreH33 : (ParityRespected comments before )) (PreH34 : (ColouredClosed comments before )) (PreH35 : (MaxImpostersOn n comments before total )) (PreH36 : forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1)))) (PreH37 : ((Znth s before 0) = (-1))) (PreH38 : ((Znth s cs 0) <> (-1))) (PreH39 : (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 )) (PreH40 : (ForwardStar n m m hs ns ts ws comments )) (PreH41 : (ForwardStarRanges n m hs ns ts ws )),
  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full nxt (2 * m ) ns )
  **  (IntArray.full stack_ (n + 1 ) ks )
|--
  “ ((Znth (Znth e ts 0) cs 0) = (Z.lxor (Znth u cs 0) (Znth e ws 0))) ”
  &&  “ ((Znth (Znth e ts 0) cs 0) >= 0) ”
  &&  “ (e <> (-1)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 500000) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (comments))) ”
  &&  “ (((@Zlength Z) (comment_sources)) = m) ”
  &&  “ (((@Zlength Z) (comment_targets)) = m) ”
  &&  “ (((@Zlength Z) (comment_kinds)) = m) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> (((((((((1 <= (Znth q comment_sources 0)) /\ ((Znth q comment_sources 0) <= n)) /\ (1 <= (Znth q comment_targets 0))) /\ ((Znth q comment_targets 0) <= n)) /\ ((Znth q comment_sources 0) <> (Znth q comment_targets 0))) /\ (((Znth q comment_kinds 0) = 0) \/ ((Znth q comment_kinds 0) = 1))) /\ ((Znth q comment_sources 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_targets 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth q comments inhabitant))))))) /\ ((Znth q comment_kinds 0) = ((@snd (Z * Z) Z) ((Znth q comments inhabitant)))))) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= n) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= n) ”
  &&  “ ((Znth u cs 0) = 1) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= n) ”
  &&  “ (0 <= c0) ”
  &&  “ (0 <= c1) ”
  &&  “ ((c0 + c1 ) <= n) ”
  &&  “ ((-1) <= e) ”
  &&  “ (e < (2 * m )) ”
  &&  “ ((e <> (-1)) -> (((((1 <= (Znth e ts 0)) /\ ((Znth e ts 0) <= n)) /\ (((Znth e ws 0) = 0) \/ ((Znth e ws 0) = 1))) /\ ((-1) <= (Znth e ns 0))) /\ ((Znth e ns 0) < (2 * m )))) ”
  &&  “ (((e <> (-1)) /\ ((Znth (Znth e ts 0) cs 0) < 0)) -> (top < n)) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < top)) -> ((1 <= (Znth j ks 0)) /\ ((Znth j ks 0) <= n))) ”
  &&  “ (((@Zlength Z) (before)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (ks)) = (n + 1 )) ”
  &&  “ (ColourValues n before ) ”
  &&  “ (ParityRespected comments before ) ”
  &&  “ (ColouredClosed comments before ) ”
  &&  “ (MaxImpostersOn n comments before total ) ”
  &&  “ forall (v0 : Z), (((1 <= v0) /\ (v0 < s)) -> ((Znth v0 before 0) <> (-1))) ”
  &&  “ ((Znth s before 0) = (-1)) ”
  &&  “ ((Znth s cs 0) <> (-1)) ”
  &&  “ (ComponentScanStrong n comments ns before cs finished ((@sublist Z) (0) (top) (ks)) u e c0 c1 ) ”
  &&  “ (ForwardStar n m m hs ns ts ws comments ) ”
  &&  “ (ForwardStarRanges n m hs ns ts ws ) ”
  &&  (((nxt + (e * sizeof(INT)))) # Int  |-> (Znth e ns 0))
  **  (IntArray.missing_i nxt e 0 (2 * m ) ns )
  **  (IntArray.full color (n + 1 ) cs )
  **  (IntArray.full wt (2 * m ) ws )
  **  (IntArray.full to (2 * m ) ts )
  **  (IntArray.full comment_u m comment_sources )
  **  (IntArray.full comment_v m comment_targets )
  **  (IntArray.full comment_diff m comment_kinds )
  **  (IntArray.full head (n + 1 ) hs )
  **  (IntArray.full stack_ (n + 1 ) ks )
.

Module Type VC_Correct.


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
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Axiom proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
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
Axiom proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34.
Axiom proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35.
Axiom proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36.
Axiom proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37.
Axiom proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38.
Axiom proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39.
Axiom proof_of_solver_partial_solve_wit_40 : solver_partial_solve_wit_40.
Axiom proof_of_solver_partial_solve_wit_41 : solver_partial_solve_wit_41.

End VC_Correct.
