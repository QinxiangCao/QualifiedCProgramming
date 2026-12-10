From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i64;  * i64;  * i64], void)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8; i32;  * i64;  * i64;  * i64], void)%ctype
  (fun '((_ as s), ((_ as n), ((_ as term), ((_ as pre), (_ as pp))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )))
  (fun '((_ as s), ((_ as n), ((_ as term), ((_ as pre), (_ as pp))))) (_ : unit) =>
  (EX (terms: (@list Z))  (real_out: R) ,
  “ (Spec text real_out ) ”
  &&  “ (PrettyTerms text terms real_out ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full term n terms )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )))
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
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (old_pre0: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (old_pre0: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH9 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |->_)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition solver_safety_wit_5 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |->_)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (69 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 69) ”
.

Definition solver_safety_wit_6 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |->_)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (73 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 73) ”
.

Definition solver_safety_wit_7 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |->_)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (79 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 79) ”
.

Definition solver_safety_wit_8 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |->_)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (85 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 85) ”
.

Definition solver_safety_wit_9 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |->_)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (89 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 89) ”
.

Definition solver_safety_wit_10 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 0)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 1)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  ((( &( "v" ) )) # Int  |-> 0)
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
).

Definition solver_safety_wit_24_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_24_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
.

Definition solver_safety_wit_25 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
).

Definition solver_safety_wit_25_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_25_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
.

Definition solver_safety_wit_26 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
).

Definition solver_safety_wit_26_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_26_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
.

Definition solver_safety_wit_27 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
).

Definition solver_safety_wit_27_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_27_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
.

Definition solver_safety_wit_28 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
).

Definition solver_safety_wit_28_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_28_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
.

Definition solver_safety_wit_29 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
).

Definition solver_safety_wit_29_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_29_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 1)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) ”
.

Definition solver_safety_wit_30 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 0)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 0)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 )) ”
).

Definition solver_safety_wit_30_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 0)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_30_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "v" ) )) # Int  |-> 0)
  **  (CharArray.full s n text )
  **  ((( &( "c" ) )) # Char  |-> (Znth i text 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 )) ”
.

Definition solver_safety_wit_31 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_32 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_38 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_40 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_41 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_42 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_43 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_44 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_45 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_pp0: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH7 : (VowelPrefixCounts text pre_values )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 pre_values 0))
  **  (Int64Array.missing_i pre 0 0 (n + 1 ) pre_values )
  **  (((pp + (0 * sizeof(INT64)))) # Int64  |-> old_pp0)
  **  (Int64Array.missing_i_shape pp 0 0 (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_46 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_pp0: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH7 : (VowelPrefixCounts text pre_values )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 pre_values 0))
  **  (Int64Array.missing_i pre 0 0 (n + 1 ) pre_values )
  **  (((pp + (0 * sizeof(INT64)))) # Int64  |-> old_pp0)
  **  (Int64Array.missing_i_shape pp 0 0 (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_47 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH7 : (((@Zlength Z) (pp_values)) = 1)) (PreH8 : ((Znth 0 pp_values 0) = (Znth 0 pre_values 0))) (PreH9 : (VowelPrefixCounts text pre_values )) (PreH10 : (PrefixCountTotals pre_values pp_values )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 1 pp_values )
  **  (Int64Array.seg_shape pp 1 (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pp (i + 1 ) ((@replace_Znth Z) (i) (((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) )) (((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pp (i + 1 ) ((@replace_Znth Z) (i) (((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) )) (((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) )) ”
).

Definition solver_safety_wit_50_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_50_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) )) ”
.

Definition solver_safety_wit_51 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 i pp_values )
  **  (((pp + (i * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_52 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 i pp_values )
  **  (((pp + (i * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_53 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH9 : (VowelPrefixCounts text pre_values )) (PreH10 : (PrefixCountTotals pre_values pp_values )),
  ((( &( "L" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full pp (n + 1 ) pp_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_54 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) )) ”
).

Definition solver_safety_wit_54_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_54_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((INT64_MIN) <= ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) )) ”
.

Definition solver_safety_wit_55 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "hi" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((L - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (L - 1 )) ”
.

Definition solver_safety_wit_56 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "hi" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_57 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  ((( &( "lo" ) )) # Int64  |->_)
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((n - L ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - L )) ”
.

Definition solver_safety_wit_58 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "lo" ) )) # Int64  |-> (Znth (n - L ) pp_values 0))
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((L - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (L - 1 )) ”
.

Definition solver_safety_wit_59 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "lo" ) )) # Int64  |-> (Znth (n - L ) pp_values 0))
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_60 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "lo" ) )) # Int64  |-> (Znth (n - L ) pp_values 0))
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) )) ”
) \/
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "lo" ) )) # Int64  |-> (Znth (n - L ) pp_values 0))
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) )) ”
).

Definition solver_safety_wit_60_split_goal_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "lo" ) )) # Int64  |-> (Znth (n - L ) pp_values 0))
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_60_split_goal_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "lo" ) )) # Int64  |-> (Znth (n - L ) pp_values 0))
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((INT64_MIN) <= (((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) )) ”
.

Definition solver_safety_wit_61 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full term ((L - 1 ) + 1 ) ((@replace_Znth Z) ((L - 1 )) ((((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) )) (((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ ((L + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (L + 1 )) ”
.

Definition solver_safety_wit_62 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full term ((L - 1 ) + 1 ) ((@replace_Znth Z) ((L - 1 )) ((((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) )) (((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "term" ) )) # Ptr  |-> term)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "pp" ) )) # Ptr  |-> pp)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (old_pre0: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_entail_wit_2 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (0 + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (0 + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 (0 + 1 ) pre_values )
  **  (Int64Array.seg_shape pre (0 + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z)  (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))),
  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (0 + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (0 + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 (0 + 1 ) pre_values )
  **  (Int64Array.seg_shape pre (0 + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_3 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (old_next: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_3_split_goal_spatial :=
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_entail_wit_4_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_4_2 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_4_3 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_4_4 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_4_5 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_4_6 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 1 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_4_7 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0) + 0 )) (((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = ((i + 1 ) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((i + 1 ) + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_entail_wit_5 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (old_pp0: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 pre_values_2 0))
  **  (Int64Array.missing_i pre 0 0 (n + 1 ) pre_values_2 )
  **  (((pp + (0 * sizeof(INT64)))) # Int64  |-> old_pp0)
  **  (Int64Array.missing_i_shape pp 0 0 (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.missing_i_shape pp 0 0 (n + 1 ) )
  **  (Int64Array.missing_i pre 0 0 (i + 1 ) pre_values )
  **  (Int64Array.full_shape term n )
|--
  EX (pre_values_2: (@list Z)) ,
  “ ((Znth 0 pre_values_2 0) = (Znth (0 - 0 ) pre_values 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i pre 0 0 (n + 1 ) pre_values_2 )
  **  (Int64Array.missing_i_shape pp 0 0 (n + 1 ) )
).

Definition solver_entail_wit_6 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH7 : (VowelPrefixCounts text pre_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 pre_values 0))
  **  (Int64Array.missing_i pre 0 0 (n + 1 ) pre_values )
  **  (((pp + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 pre_values 0))
  **  (Int64Array.missing_i_shape pp 0 0 (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (pp_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (((@Zlength Z) (pp_values)) = 1) ”
  &&  “ ((Znth 0 pp_values 0) = (Znth 0 pre_values_2 0)) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg pp 0 1 pp_values )
  **  (Int64Array.seg_shape pp 1 (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z))  (PreH1 : ((Znth 0 pre_values 0) <= INT64_MAX)) (PreH2 : ((Znth 0 pre_values 0) >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH9 : (VowelPrefixCounts text pre_values )),
  (Int64Array.full_shape term n )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 pre_values 0))
  **  (Int64Array.missing_i pre 0 0 (n + 1 ) pre_values )
  **  (((pp + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 pre_values 0))
  **  (Int64Array.missing_i_shape pp 0 0 (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (pp_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ (((@Zlength Z) (pp_values)) = 1) ”
  &&  “ ((Znth 0 pp_values 0) = (Znth 0 pre_values_2 0)) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg pp 0 1 pp_values )
  **  (Int64Array.seg_shape pp 1 (n + 1 ) )
).

Definition solver_entail_wit_7 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH7 : (((@Zlength Z) (pp_values)) = 1)) (PreH8 : ((Znth 0 pp_values 0) = (Znth 0 pre_values 0))) (PreH9 : (VowelPrefixCounts text pre_values )) (PreH10 : (PrefixCountTotals pre_values pp_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 1 pp_values )
  **  (Int64Array.seg_shape pp 1 (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (pp_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = 1) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg pp 0 1 pp_values_2 )
  **  (Int64Array.seg_shape pp 1 (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (pre_values: (@list Z)) (pp_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH7 : (((@Zlength Z) (pp_values)) = 1)) (PreH8 : ((Znth 0 pp_values 0) = (Znth 0 pre_values 0))) (PreH9 : (VowelPrefixCounts text pre_values )) (PreH10 : (PrefixCountTotals pre_values pp_values )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (pre_values: (@list Z)) (pp_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH7 : (((@Zlength Z) (pp_values)) = 1)) (PreH8 : ((Znth 0 pp_values 0) = (Znth 0 pre_values 0))) (PreH9 : (VowelPrefixCounts text pre_values )) (PreH10 : (PrefixCountTotals pre_values pp_values )),
  forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))
.

Definition solver_entail_wit_8 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : (VowelPrefixCounts text pre_values )) (PreH13 : (PrefixCountTotals pre_values pp_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 i pp_values )
  **  (Int64Array.seg_shape pp i (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (pp_values_2: (@list Z))  (old_next: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg pp 0 i pp_values_2 )
  **  (((pp + (i * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : (VowelPrefixCounts text pre_values )) (PreH13 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.seg_shape pp (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape term n )
|--
  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
).

Definition solver_entail_wit_8_split_goal_spatial :=
forall (text: (@list Z)) (n: Z) (term: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : (VowelPrefixCounts text pre_values )) (PreH13 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.seg_shape pp (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape term n )
|--
  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
.

Definition solver_entail_wit_9 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pp (i + 1 ) ((@replace_Znth Z) (i) (((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) )) (((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (pp_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg pp 0 (i + 1 ) pp_values_2 )
  **  (Int64Array.seg_shape pp (i + 1 ) (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pp (i + 1 ) ((@replace_Znth Z) (i) (((Znth ((i - 1 ) - 0 ) pp_values 0) + (Znth i pre_values 0) )) (((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  EX (pp_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values_2 ) ”
  &&  (Int64Array.full_shape term n )
  **  (Int64Array.seg pp 0 (i + 1 ) pp_values_2 )
  **  (Int64Array.seg_shape pp (i + 1 ) (n + 1 ) )
).

Definition solver_entail_wit_10 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : (VowelPrefixCounts text pre_values )) (PreH13 : (PrefixCountTotals pre_values pp_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 i pp_values )
  **  (Int64Array.seg_shape pp i (n + 1 ) )
|--
  EX (pre_values_2: (@list Z))  (pp_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.full pp (n + 1 ) pp_values_2 )
) \/
(
forall (text: (@list Z)) (n: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : (VowelPrefixCounts text pre_values )) (PreH13 : (PrefixCountTotals pre_values pp_values )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (((@Zlength Z) (text)) + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  emp
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : (VowelPrefixCounts text pre_values )) (PreH13 : (PrefixCountTotals pre_values pp_values )),
  forall (k : Z), (((0 <= k) /\ (k < (((@Zlength Z) (text)) + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))
.

Definition solver_entail_wit_11 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH9 : (VowelPrefixCounts text pre_values )) (PreH10 : (PrefixCountTotals pre_values pp_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full pp (n + 1 ) pp_values )
|--
  EX (pre_values_2: (@list Z))  (pp_values_2: (@list Z))  (terms: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (terms)) = (1 - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (1 - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values_2 ) ”
  &&  “ (PrettyTermPrefix text terms ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.full pp (n + 1 ) pp_values_2 )
  **  (Int64Array.seg term 0 (1 - 1 ) terms )
  **  (Int64Array.seg_shape term (1 - 1 ) n )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre_values: (@list Z)) (pp_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH9 : (VowelPrefixCounts text pre_values )) (PreH10 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full_shape term n )
|--
  EX (terms: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (terms)) = (1 - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (1 - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  “ (PrettyTermPrefix text terms ) ”
  &&  (Int64Array.seg term 0 (1 - 1 ) terms )
  **  (Int64Array.seg_shape term (1 - 1 ) n )
).

Definition solver_entail_wit_12 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (L: Z)  (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1 ))) (PreH8 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH14 : (VowelPrefixCounts text pre_values )) (PreH15 : (PrefixCountTotals pre_values pp_values )) (PreH16 : (PrettyTermPrefix text terms )),
  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 (L - 1 ) terms )
  **  (Int64Array.seg_shape term (L - 1 ) n )
|--
  EX (pre_values_2: (@list Z))  (pp_values_2: (@list Z))  (terms_2: (@list Z))  (old_next: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= n) ”
  &&  “ (((@Zlength Z) (terms_2)) = (L - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms_2 0)) /\ ((Znth k terms_2 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values_2 ) ”
  &&  “ (PrettyTermPrefix text terms_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.full pp (n + 1 ) pp_values_2 )
  **  (Int64Array.seg term 0 (L - 1 ) terms_2 )
  **  (((term + ((L - 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (L: Z)  (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1 ))) (PreH8 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH14 : (VowelPrefixCounts text pre_values )) (PreH15 : (PrefixCountTotals pre_values pp_values )) (PreH16 : (PrettyTermPrefix text terms )),
  (Int64Array.seg_shape term ((L - 1 ) + 1 ) n )
|--
  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
).

Definition solver_entail_wit_12_split_goal_spatial :=
forall (text: (@list Z)) (n: Z) (term: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (L: Z)  (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1 ))) (PreH8 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH14 : (VowelPrefixCounts text pre_values )) (PreH15 : (PrefixCountTotals pre_values pp_values )) (PreH16 : (PrettyTermPrefix text terms )),
  (Int64Array.seg_shape term ((L - 1 ) + 1 ) n )
|--
  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
.

Definition solver_entail_wit_13 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full term ((L - 1 ) + 1 ) ((@replace_Znth Z) ((L - 1 )) ((((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) )) (((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  EX (pre_values_2: (@list Z))  (pp_values_2: (@list Z))  (terms_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= (L + 1 )) ”
  &&  “ ((L + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (terms_2)) = ((L + 1 ) - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values_2 0)) /\ ((Znth k pp_values_2 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((L + 1 ) - 1 ))) -> ((0 <= (Znth k terms_2 0)) /\ ((Znth k terms_2 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values_2 ) ”
  &&  “ (PrefixCountTotals pre_values_2 pp_values_2 ) ”
  &&  “ (PrettyTermPrefix text terms_2 ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.full pp (n + 1 ) pp_values_2 )
  **  (Int64Array.seg term 0 ((L + 1 ) - 1 ) terms_2 )
  **  (Int64Array.seg_shape term ((L + 1 ) - 1 ) n )
) \/
(
forall (text: (@list Z)) (n: Z) (term: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full term ((L - 1 ) + 1 ) ((@replace_Znth Z) ((L - 1 )) ((((Znth n pp_values 0) - (Znth (L - 1 ) pp_values 0) ) - (Znth (n - L ) pp_values 0) )) (((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  EX (terms_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= (L + 1 )) ”
  &&  “ ((L + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (terms_2)) = ((L + 1 ) - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((L + 1 ) - 1 ))) -> ((0 <= (Znth k terms_2 0)) /\ ((Znth k terms_2 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  “ (PrettyTermPrefix text terms_2 ) ”
  &&  (Int64Array.seg term 0 ((L + 1 ) - 1 ) terms_2 )
  **  (Int64Array.seg_shape term ((L + 1 ) - 1 ) n )
).

Definition solver_return_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (L: Z)  (PreH1 : (L > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1 ))) (PreH8 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH14 : (VowelPrefixCounts text pre_values )) (PreH15 : (PrefixCountTotals pre_values pp_values )) (PreH16 : (PrettyTermPrefix text terms )),
  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 (L - 1 ) terms )
  **  (Int64Array.seg_shape term (L - 1 ) n )
|--
  EX (terms_2: (@list Z))  (real_out: R) ,
  “ (Spec text real_out ) ”
  &&  “ (PrettyTerms text terms_2 real_out ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full term n terms_2 )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (L: Z)  (PreH1 : (L > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1 ))) (PreH8 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH14 : (VowelPrefixCounts text pre_values )) (PreH15 : (PrefixCountTotals pre_values pp_values )) (PreH16 : (PrettyTermPrefix text terms )),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full pp (n + 1 ) pp_values )
|--
  EX (real_out: R) ,
  “ (Spec text real_out ) ”
  &&  “ (PrettyTerms text terms real_out ) ”
  &&  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
).

Definition solver_partial_solve_wit_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH9 : (VowelPrefixCounts text pre_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i text 0))
  **  (CharArray.missing_i s i 0 n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 85) ”
  &&  “ ((Znth i text 0) <> 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre i 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 85)) (PreH2 : ((Znth i text 0) <> 79)) (PreH3 : ((Znth i text 0) <> 73)) (PreH4 : ((Znth i text 0) <> 69)) (PreH5 : ((Znth i text 0) <> 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Z) (text)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 85) ”
  &&  “ ((Znth i text 0) <> 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre i 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_5 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 73)) (PreH2 : ((Znth i text 0) <> 69)) (PreH3 : ((Znth i text 0) <> 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_6 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre i 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_7 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_8 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre i 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_9 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 69)) (PreH2 : ((Znth i text 0) <> 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_10 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre i 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_11 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 79)) (PreH2 : ((Znth i text 0) <> 73)) (PreH3 : ((Znth i text 0) <> 69)) (PreH4 : ((Znth i text 0) <> 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Z) (text)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_12 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 89) ”
  &&  “ ((Znth i text 0) <> 85) ”
  &&  “ ((Znth i text 0) <> 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre i 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_13 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) = 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) = 89) ”
  &&  “ ((Znth i text 0) <> 85) ”
  &&  “ ((Znth i text 0) <> 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_14 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) <> 89) ”
  &&  “ ((Znth i text 0) <> 85) ”
  &&  “ ((Znth i text 0) <> 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre i 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_15 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : ((Znth i text 0) <> 89)) (PreH2 : ((Znth i text 0) <> 85)) (PreH3 : ((Znth i text 0) <> 79)) (PreH4 : ((Znth i text 0) <> 73)) (PreH5 : ((Znth i text 0) <> 69)) (PreH6 : ((Znth i text 0) <> 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Z) (text)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (pre_values)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
|--
  “ ((Znth i text 0) <> 89) ”
  &&  “ ((Znth i text 0) <> 85) ”
  &&  “ ((Znth i text 0) <> 79) ”
  &&  “ ((Znth i text 0) <> 73) ”
  &&  “ ((Znth i text 0) <> 69) ”
  &&  “ ((Znth i text 0) <> 65) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )
.

Definition solver_partial_solve_wit_16 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 i pp_values )
  **  (((pp + (i * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  (((pp + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i - 1 ) - 0 ) pp_values 0))
  **  (Int64Array.missing_i pp (i - 1 ) 0 i pp_values )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((pp + (i * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
.

Definition solver_partial_solve_wit_17 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.seg pp 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth i pre_values 0))
  **  (Int64Array.missing_i pre i 0 (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
.

Definition solver_partial_solve_wit_18 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (pp_values)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH11 : (VowelPrefixCounts text pre_values )) (PreH12 : (PrefixCountTotals pre_values pp_values )),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg pp 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  (((pp + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pp i 0 (i + 1 ) ((@app Z) (pp_values) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.missing_i_shape pp i i (n + 1 ) )
.

Definition solver_partial_solve_wit_19 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 (L - 1 ) terms )
  **  (((term + ((L - 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= n) ”
  &&  “ (((@Zlength Z) (terms)) = (L - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  “ (PrettyTermPrefix text terms ) ”
  &&  (((pp + (n * sizeof(INT64)))) # Int64  |-> (Znth n pp_values 0))
  **  (Int64Array.missing_i pp n 0 (n + 1 ) pp_values )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg term 0 (L - 1 ) terms )
  **  (((term + ((L - 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
.

Definition solver_partial_solve_wit_20 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= n) ”
  &&  “ (((@Zlength Z) (terms)) = (L - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  “ (PrettyTermPrefix text terms ) ”
  &&  (((pp + ((L - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (L - 1 ) pp_values 0))
  **  (Int64Array.missing_i pp (L - 1 ) 0 (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
.

Definition solver_partial_solve_wit_21 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= n) ”
  &&  “ (((@Zlength Z) (terms)) = (L - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  “ (PrettyTermPrefix text terms ) ”
  &&  (((pp + ((n - L ) * sizeof(INT64)))) # Int64  |-> (Znth (n - L ) pp_values 0))
  **  (Int64Array.missing_i pp (n - L ) 0 (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
.

Definition solver_partial_solve_wit_22 :=
forall (text: (@list Z)) (s: Z) (n: Z) (term: Z) (pre: Z) (pp: Z) (pre_values: (@list Z)) (pp_values: (@list Z)) (terms: (@list Z)) (old_next: Z) (L: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Z) (terms)) = (L - 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pp_values)) = (n + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 ))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n ))))) (PreH13 : (VowelPrefixCounts text pre_values )) (PreH14 : (PrefixCountTotals pre_values pp_values )) (PreH15 : (PrettyTermPrefix text terms )),
  (Int64Array.full pp (n + 1 ) pp_values )
  **  (Int64Array.seg term 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((65 <= (Znth k text 0)) /\ ((Znth k text 0) <= 90))) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= n) ”
  &&  “ (((@Zlength Z) (terms)) = (L - 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pp_values)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= k))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n + 1 ))) -> ((0 <= (Znth k pp_values 0)) /\ ((Znth k pp_values 0) <= ((k * (k + 1 ) ) ÷ 2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (L - 1 ))) -> ((0 <= (Znth k terms 0)) /\ ((Znth k terms 0) <= (n * n )))) ”
  &&  “ (VowelPrefixCounts text pre_values ) ”
  &&  “ (PrefixCountTotals pre_values pp_values ) ”
  &&  “ (PrettyTermPrefix text terms ) ”
  &&  (((term + ((L - 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i term (L - 1 ) 0 ((L - 1 ) + 1 ) ((@app Z) (terms) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (Int64Array.full pp (n + 1 ) pp_values )
  **  (CharArray.full s n text )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.missing_i_shape term (L - 1 ) (L - 1 ) n )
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
Axiom proof_of_solver_safety_wit_60 : solver_safety_wit_60.
Axiom proof_of_solver_safety_wit_61 : solver_safety_wit_61.
Axiom proof_of_solver_safety_wit_62 : solver_safety_wit_62.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4.
Axiom proof_of_solver_entail_wit_4_5 : solver_entail_wit_4_5.
Axiom proof_of_solver_entail_wit_4_6 : solver_entail_wit_4_6.
Axiom proof_of_solver_entail_wit_4_7 : solver_entail_wit_4_7.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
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

End VC_Correct.
