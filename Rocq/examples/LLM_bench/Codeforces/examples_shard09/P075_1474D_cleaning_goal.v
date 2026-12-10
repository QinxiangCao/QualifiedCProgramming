From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i64;  * i64;  * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32;  * i64;  * i64;  * i8;  * i8], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as pre), ((_ as suf), ((_ as okpre), (_ as oksuf)))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )))
  (fun '((_ as a), ((_ as n), ((_ as pre), ((_ as suf), ((_ as okpre), (_ as oksuf)))))) retval =>
  (“ (Spec values retval ) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )))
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
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (old_pre0: Z) (old_okpre0: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> old_okpre0)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (old_pre0: Z) (old_okpre0: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> old_okpre0)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (old_okpre0: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> old_okpre0)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (old_okpre0: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> old_okpre0)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> 1)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) ”
).

Definition solver_safety_wit_6_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_6_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) >= 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (1) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) >= 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (1) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) < 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) < 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_suf_terminal: Z) (old_oksuf_terminal: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH7 : (PrefixResidualState values pre_values okpre_values )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> old_suf_terminal)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> old_oksuf_terminal)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_suf_terminal: Z) (old_oksuf_terminal: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH7 : (PrefixResidualState values pre_values okpre_values )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> old_suf_terminal)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> old_oksuf_terminal)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_suf_terminal: Z) (old_oksuf_terminal: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH7 : (PrefixResidualState values pre_values okpre_values )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> old_suf_terminal)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> old_oksuf_terminal)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_oksuf_terminal: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH7 : (PrefixResidualState values pre_values okpre_values )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> old_oksuf_terminal)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_oksuf_terminal: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH7 : (PrefixResidualState values pre_values okpre_values )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> old_oksuf_terminal)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_oksuf_terminal: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH7 : (PrefixResidualState values pre_values okpre_values )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> old_oksuf_terminal)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) )) ”
).

Definition solver_safety_wit_25_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_25_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) )) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH17 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH17 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (suf_leading)) = i)) (PreH13 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH17 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_31 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (new_oksuf_i = 0)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH18 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_32 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (new_oksuf_i = 0)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH18 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (new_oksuf_i = 1)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH18 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (new_oksuf_i = 1)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH18 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n okpre_values 0) <> 0)) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_36 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) = 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n okpre_values 0) = 0)) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) <> 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_40 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_41 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_42 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_43 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) )) ”
).

Definition solver_safety_wit_43_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_43_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((INT64_MIN) <= ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) )) ”
.

Definition solver_safety_wit_44 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_46 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_47 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "x" ) )) # Int64  |->_)
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_49 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |->_)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |->_)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) )) ”
).

Definition solver_safety_wit_49_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |->_)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_49_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |->_)
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((INT64_MIN) <= ((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) )) ”
.

Definition solver_safety_wit_50 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |-> ((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ))
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_51 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |-> ((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ))
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_52 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |-> ((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ))
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_53 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) = (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  ((( &( "y" ) )) # Int64  |-> ((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ))
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  ((( &( "x" ) )) # Int64  |-> ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ))
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_54 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <> (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_55 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <> (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) = 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) = 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) = 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_59 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) = 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_60 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) < 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_61 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) < 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_62 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) < 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_63 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) < 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_64 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "suf" ) )) # Ptr  |-> suf)
  **  ((( &( "okpre" ) )) # Ptr  |-> okpre)
  **  ((( &( "oksuf" ) )) # Ptr  |-> oksuf)
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (old_pre0: Z)  (old_okpre0: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> old_okpre0)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> 1)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values: (@list Z))  (okpre_values: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = 1) ”
  &&  “ (((@Zlength Z) (okpre_values)) = 1) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 1 pre_values )
  **  (Int64Array.seg_shape pre 1 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 1 okpre_values )
  **  (CharArray.seg_shape okpre 1 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z)  (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))),
  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (((okpre + (0 * sizeof(CHAR)))) # Char  |-> 1)
  **  (CharArray.missing_i_shape okpre 0 0 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values: (@list Z))  (okpre_values: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values)) = 1) ”
  &&  “ (((@Zlength Z) (okpre_values)) = 1) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.seg pre 0 1 pre_values )
  **  (Int64Array.seg_shape pre 1 (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 1 okpre_values )
  **  (CharArray.seg_shape okpre 1 (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.seg_shape pre i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 i okpre_values )
  **  (CharArray.seg_shape okpre i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (old_pre_i: Z)  (old_okpre_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = i) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 i pre_values_2 )
  **  (((pre + (i * sizeof(INT64)))) # Int64  |-> old_pre_i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 i okpre_values_2 )
  **  (((okpre + (i * sizeof(CHAR)))) # Char  |-> old_okpre_i)
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_entail_wit_3_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_entail_wit_4_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 (i + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 (i + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_entail_wit_4_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) >= 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (1) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 (i + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) >= 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (1) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 (i + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_entail_wit_4_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) < 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 (i + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) < 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.full okpre (i + 1 ) ((@replace_Znth Z) (i) (0) (((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.seg pre 0 (i + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 (i + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape okpre (i + 1 ) (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_entail_wit_5 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (Int64Array.seg_shape pre i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 i okpre_values )
  **  (CharArray.seg_shape okpre i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (old_suf_terminal: Z)  (old_oksuf_terminal: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> old_suf_terminal)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> old_oksuf_terminal)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength Z) (values)))) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength Z) (values)))) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))
.

Definition solver_entail_wit_6 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z))  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH7 : (PrefixResidualState values pre_values okpre_values )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> 1)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values: (@list Z))  (oksuf_values: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - n )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - n )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (n + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - n ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - n ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 (n + 1 ) )
  **  (Int64Array.seg suf (n + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 (n + 1 ) )
  **  (CharArray.seg oksuf (n + 1 ) (n + 2 ) oksuf_values )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z))  (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (((suf + ((n + 1 ) * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape suf (n + 1 ) 0 (n + 2 ) )
  **  (((oksuf + ((n + 1 ) * sizeof(CHAR)))) # Char  |-> 1)
  **  (CharArray.missing_i_shape oksuf (n + 1 ) 0 (n + 2 ) )
|--
  EX (suf_values: (@list Z))  (oksuf_values: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - n )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - n )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (n + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - n ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - n ) - q ) )))) ”
  &&  (Int64Array.seg_shape suf 0 (n + 1 ) )
  **  (Int64Array.seg suf (n + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (n + 1 ) )
  **  (CharArray.seg oksuf (n + 1 ) (n + 2 ) oksuf_values )
).

Definition solver_entail_wit_7 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 1)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_prefix: (@list Z))  (oksuf_prefix: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_prefix)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i >= 1)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
|--
  EX (suf_prefix: (@list Z))  (oksuf_prefix: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_prefix)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
).

Definition solver_entail_wit_8 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full suf (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) )) (suf_prefix)) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_leading: (@list Z))  (oksuf_prefix_2: (@list Z))  (new_suf_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_prefix_2)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values_2 0) )) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i) ”
  &&  “ (new_suf_i <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix_2 )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.missing_i suf i 0 (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) )) (suf_prefix)) )
|--
  EX (suf_leading: (@list Z)) ,
  “ (((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ) = (Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0) )) (suf_prefix)) 0)) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) )) ”
  &&  “ (((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ) <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.seg suf 0 i suf_leading )
).

Definition solver_entail_wit_9_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (suf_leading)) = i)) (PreH13 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH17 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (CharArray.full oksuf (i + 1 ) ((@replace_Znth Z) (i) (0) (oksuf_prefix)) )
  **  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
|--
  (EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_leading_2: (@list Z))  (oksuf_leading: (@list Z))  (new_suf_i_2: Z)  (new_oksuf_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading_2)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_leading)) = i) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ (new_suf_i_2 = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values_2 0) )) ”
  &&  “ (new_oksuf_i = 0) ”
  &&  “ ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2))) ”
  &&  “ ((((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2)) -> (new_oksuf_i = 1)) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i_2) ”
  &&  “ (new_suf_i_2 <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 i suf_leading_2 )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i_2)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 ))
  ||
  (EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_leading_2: (@list Z))  (oksuf_leading: (@list Z))  (new_suf_i_2: Z)  (new_oksuf_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading_2)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_leading)) = i) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ (new_suf_i_2 = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values_2 0) )) ”
  &&  “ (new_oksuf_i = 1) ”
  &&  “ ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2))) ”
  &&  “ ((((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2)) -> (new_oksuf_i = 1)) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i_2) ”
  &&  “ (new_suf_i_2 <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 i suf_leading_2 )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i_2)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 ))
.

Definition solver_entail_wit_9_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) 0) >= 0)) (PreH2 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (suf_leading)) = i)) (PreH14 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH17 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH18 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (CharArray.full oksuf (i + 1 ) ((@replace_Znth Z) (i) (1) (oksuf_prefix)) )
  **  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
|--
  (EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_leading_2: (@list Z))  (oksuf_leading: (@list Z))  (new_suf_i_2: Z)  (new_oksuf_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading_2)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_leading)) = i) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ (new_suf_i_2 = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values_2 0) )) ”
  &&  “ (new_oksuf_i = 0) ”
  &&  “ ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2))) ”
  &&  “ ((((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2)) -> (new_oksuf_i = 1)) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i_2) ”
  &&  “ (new_suf_i_2 <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 i suf_leading_2 )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i_2)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 ))
  ||
  (EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_leading_2: (@list Z))  (oksuf_leading: (@list Z))  (new_suf_i_2: Z)  (new_oksuf_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading_2)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_leading)) = i) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ (new_suf_i_2 = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values_2 0) )) ”
  &&  “ (new_oksuf_i = 1) ”
  &&  “ ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2))) ”
  &&  “ ((((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2)) -> (new_oksuf_i = 1)) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i_2) ”
  &&  “ (new_suf_i_2 <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 i suf_leading_2 )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i_2)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 ))
.

Definition solver_entail_wit_9_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) 0) < 0)) (PreH2 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (suf_leading)) = i)) (PreH14 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH17 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH18 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (CharArray.full oksuf (i + 1 ) ((@replace_Znth Z) (i) (0) (oksuf_prefix)) )
  **  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
|--
  (EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_leading_2: (@list Z))  (oksuf_leading: (@list Z))  (new_suf_i_2: Z)  (new_oksuf_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading_2)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_leading)) = i) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ (new_suf_i_2 = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values_2 0) )) ”
  &&  “ (new_oksuf_i = 0) ”
  &&  “ ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2))) ”
  &&  “ ((((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2)) -> (new_oksuf_i = 1)) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i_2) ”
  &&  “ (new_suf_i_2 <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 i suf_leading_2 )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i_2)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 ))
  ||
  (EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z))  (suf_leading_2: (@list Z))  (oksuf_leading: (@list Z))  (new_suf_i_2: Z)  (new_oksuf_i: Z) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading_2)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_leading)) = i) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ (new_suf_i_2 = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values_2 0) )) ”
  &&  “ (new_oksuf_i = 1) ”
  &&  “ ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2))) ”
  &&  “ ((((Znth 0 oksuf_values_2 0) = 1) /\ (0 <= new_suf_i_2)) -> (new_oksuf_i = 1)) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i_2) ”
  &&  “ (new_suf_i_2 <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg suf 0 i suf_leading_2 )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i_2)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values_2 ))
.

Definition solver_entail_wit_10_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (new_oksuf_i = 0)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH18 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values ((i - 1 ) + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1 ) ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - (i - 1 ) ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 ((i - 1 ) + 1 ) )
  **  (Int64Array.seg suf ((i - 1 ) + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 ((i - 1 ) + 1 ) )
  **  (CharArray.seg oksuf ((i - 1 ) + 1 ) (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (new_suf_i <= INT64_MAX)) (PreH2 : (new_suf_i >= INT64_MIN)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (suf_leading)) = i)) (PreH14 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH17 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH18 : (new_oksuf_i = 0)) (PreH19 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH20 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH21 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH22 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values ((i - 1 ) + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1 ) ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - (i - 1 ) ) - q ) )))) ”
  &&  (Int64Array.seg_shape suf 0 ((i - 1 ) + 1 ) )
  **  (Int64Array.seg suf ((i - 1 ) + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.seg_shape oksuf 0 ((i - 1 ) + 1 ) )
  **  (CharArray.seg oksuf ((i - 1 ) + 1 ) (n + 2 ) oksuf_values_2 )
).

Definition solver_entail_wit_10_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (new_oksuf_i = 1)) (PreH17 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH18 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH19 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH20 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH22 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values ((i - 1 ) + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1 ) ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - (i - 1 ) ) - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 ((i - 1 ) + 1 ) )
  **  (Int64Array.seg suf ((i - 1 ) + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 ((i - 1 ) + 1 ) )
  **  (CharArray.seg oksuf ((i - 1 ) + 1 ) (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_leading: (@list Z)) (new_suf_i: Z) (new_oksuf_i: Z) (i: Z)  (PreH1 : (new_suf_i <= INT64_MAX)) (PreH2 : (new_suf_i >= INT64_MIN)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (suf_leading)) = i)) (PreH14 : (((@Zlength Z) (oksuf_leading)) = i)) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH17 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH18 : (new_oksuf_i = 1)) (PreH19 : ((new_oksuf_i = 1) -> (((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)))) (PreH20 : ((((Znth 0 oksuf_values 0) = 1) /\ (0 <= new_suf_i)) -> (new_oksuf_i = 1))) (PreH21 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH22 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg oksuf 0 i oksuf_leading )
  **  (((oksuf + (i * sizeof(CHAR)))) # Char  |-> new_oksuf_i)
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = ((n + 1 ) - (i - 1 ) )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values ((i - 1 ) + 1 ) suf_values_2 oksuf_values_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values_2)))) -> ((((-1000000000) * ((n - (i - 1 ) ) - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * ((n - (i - 1 ) ) - q ) )))) ”
  &&  (Int64Array.seg_shape suf 0 ((i - 1 ) + 1 ) )
  **  (Int64Array.seg suf ((i - 1 ) + 1 ) (n + 2 ) suf_values_2 )
  **  (CharArray.seg_shape oksuf 0 ((i - 1 ) + 1 ) )
  **  (CharArray.seg oksuf ((i - 1 ) + 1 ) (n + 2 ) oksuf_values_2 )
).

Definition solver_entail_wit_11_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n okpre_values 0) = 0)) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 1 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n okpre_values 0) = 0)) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values_2 okpre_values oksuf_values_2 1 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
).

Definition solver_entail_wit_11_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) <> 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 1 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (suf: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) <> 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  EX (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values_2 okpre_values oksuf_values_2 1 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
).

Definition solver_entail_wit_12_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <> (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <> (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_12_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) <> (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) )
.

Definition solver_entail_wit_12_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) = 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) = 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_12_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) = 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) )
.

Definition solver_entail_wit_12_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) = 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) = 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_12_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) = 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) )
.

Definition solver_entail_wit_12_4 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) < 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) < 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_12_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) < 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) )
.

Definition solver_entail_wit_12_5 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) < 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  EX (pre_values_2: (@list Z))  (okpre_values_2: (@list Z))  (suf_values_2: (@list Z))  (oksuf_values_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (pre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values_2)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values_2 okpre_values_2 ) ”
  &&  “ (SuffixResidualState values 1 suf_values_2 oksuf_values_2 ) ”
  &&  “ (CheckedSwapPrefix values pre_values_2 suf_values_2 okpre_values_2 oksuf_values_2 (i + 1 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values_2 0)) /\ ((Znth k pre_values_2 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values_2 0)) /\ ((Znth q suf_values_2 0) <= (1000000000 * (n - q ) )))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values_2 )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values_2 )
  **  (CharArray.full okpre (n + 1 ) okpre_values_2 )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) < 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  TT && emp 
|--
  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_12_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) < 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values (i + 1 ) )
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (Spec values 0 ) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (Spec values 0 ) ”
  &&  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (Spec values 0 ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_return_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) = (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (Spec values 1 ) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) = (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (Spec values 1 ) ”
  &&  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_return_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) = (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (Spec values 1 ) ”
.

Definition solver_return_wit_2_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) = (Znth ((i + 2 ) - 1 ) suf_values 0))) (PreH2 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH3 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH4 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH5 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH6 : (i < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH16 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH17 : (PrefixResidualState values pre_values okpre_values )) (PreH18 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH19 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_return_wit_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) = 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (Spec values 1 ) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
) \/
(
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) = 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (Spec values 1 ) ”
  &&  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
).

Definition solver_return_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) = 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (Spec values 1 ) ”
.

Definition solver_return_wit_3_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n pre_values 0) = 0)) (PreH2 : ((Znth n okpre_values 0) <> 0)) (PreH3 : (i < 1)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (((pre + (i * sizeof(INT64)))) # Int64  |-> old_pre_i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 i okpre_values )
  **  (((okpre + (i * sizeof(CHAR)))) # Char  |-> old_okpre_i)
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i ((@cons Z) (0) (values)) 0))
  **  (Int64Array.missing_i a i 0 (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg pre 0 i pre_values )
  **  (((pre + (i * sizeof(INT64)))) # Int64  |-> old_pre_i)
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.seg okpre 0 i okpre_values )
  **  (((okpre + (i * sizeof(CHAR)))) # Char  |-> old_okpre_i)
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((pre + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0))
  **  (Int64Array.missing_i pre (i - 1 ) 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.seg pre 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre i 0 (i + 1 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = i)) (PreH8 : (((@Zlength Z) (okpre_values)) = i)) (PreH9 : (PrefixResidualState values pre_values okpre_values )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((okpre + ((i - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0))
  **  (CharArray.missing_i okpre (i - 1 ) 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0))
  **  (Int64Array.missing_i pre i 0 (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = i)) (PreH9 : (((@Zlength Z) (okpre_values)) = i)) (PreH10 : (PrefixResidualState values pre_values okpre_values )) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((okpre + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i okpre i 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) >= 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) >= 0) ”
  &&  “ ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((okpre + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i okpre i 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (old_pre_i: Z) (old_okpre_i: Z) (i: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) < 0)) (PreH2 : ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = i)) (PreH10 : (((@Zlength Z) (okpre_values)) = i)) (PreH11 : (PrefixResidualState values pre_values okpre_values )) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))),
  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (CharArray.seg okpre 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
|--
  “ ((Znth i ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) 0) < 0) ”
  &&  “ ((Znth ((i - 1 ) - 0 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = i) ”
  &&  “ (((@Zlength Z) (okpre_values)) = i) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  (((okpre + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i okpre i 0 (i + 1 ) ((@app Z) (okpre_values) (((@cons Z) (old_okpre_i) ((@nil Z))))) )
  **  (Int64Array.full pre (i + 1 ) ((@replace_Znth Z) (i) (((Znth i ((@cons Z) (0) (values)) 0) - (Znth ((i - 1 ) - 0 ) ((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))) 0) )) (((@app Z) (pre_values) (((@cons Z) (old_pre_i) ((@nil Z))))))) )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.missing_i_shape pre i i (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.missing_i_shape okpre i i (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_prefix)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i ((@cons Z) (0) (values)) 0))
  **  (Int64Array.missing_i a i 0 (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_prefix)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((suf + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i + 1 ) - (i + 1 ) ) suf_values 0))
  **  (Int64Array.missing_i suf (i + 1 ) (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
.

Definition solver_partial_solve_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_prefix: (@list Z)) (oksuf_prefix: (@list Z)) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_prefix)) = (i + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 (i + 1 ) suf_prefix )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_prefix)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i suf i 0 (i + 1 ) suf_prefix )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
.

Definition solver_partial_solve_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH10 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (suf_leading)) = i)) (PreH12 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH16 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH17 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) )) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i) ”
  &&  “ (new_suf_i <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((oksuf + ((i + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0))
  **  (CharArray.missing_i oksuf (i + 1 ) (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf 0 i suf_leading )
  **  (((suf + (i * sizeof(INT64)))) # Int64  |-> new_suf_i)
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
.

Definition solver_partial_solve_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (suf_leading)) = i)) (PreH13 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH17 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
|--
  “ ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) )) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i) ”
  &&  “ (new_suf_i <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) 0))
  **  (Int64Array.missing_i suf i 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
.

Definition solver_partial_solve_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (suf_leading)) = i)) (PreH13 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH16 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH17 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH18 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
|--
  “ ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) )) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i) ”
  &&  “ (new_suf_i <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((oksuf + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i oksuf i 0 (i + 1 ) oksuf_prefix )
  **  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
.

Definition solver_partial_solve_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) 0) >= 0)) (PreH2 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (suf_leading)) = i)) (PreH14 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH17 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH18 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
|--
  “ ((Znth (i - 0 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) 0) >= 0) ”
  &&  “ ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) )) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i) ”
  &&  “ (new_suf_i <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((oksuf + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i oksuf i 0 (i + 1 ) oksuf_prefix )
  **  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
.

Definition solver_partial_solve_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (suf_leading: (@list Z)) (oksuf_prefix: (@list Z)) (new_suf_i: Z) (i: Z)  (PreH1 : ((Znth (i - 0 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) 0) < 0)) (PreH2 : ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (((@Zlength Z) (suf_leading)) = i)) (PreH14 : (((@Zlength Z) (oksuf_prefix)) = (i + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH17 : (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) ))) (PreH18 : (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i)) (PreH19 : (new_suf_i <= (1000000000 * ((n - i ) + 1 ) ))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg oksuf 0 (i + 1 ) oksuf_prefix )
|--
  “ ((Znth (i - 0 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) 0) < 0) ”
  &&  “ ((Znth ((i + 1 ) - (i + 1 ) ) oksuf_values 0) <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (suf_leading)) = i) ”
  &&  “ (((@Zlength Z) (oksuf_prefix)) = (i + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ (new_suf_i = ((Znth (i - 1 ) values 0) - (Znth 0 suf_values 0) )) ”
  &&  “ (((-1000000000) * ((n - i ) + 1 ) ) <= new_suf_i) ”
  &&  “ (new_suf_i <= (1000000000 * ((n - i ) + 1 ) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((oksuf + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i oksuf i 0 (i + 1 ) oksuf_prefix )
  **  (Int64Array.seg suf 0 (i + 1 ) ((@app Z) (suf_leading) (((@cons Z) (new_suf_i) ((@nil Z))))) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
.

Definition solver_partial_solve_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i < 1)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH14 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ (i < 1) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((okpre + (n * sizeof(CHAR)))) # Char  |-> (Znth n okpre_values 0))
  **  (CharArray.missing_i okpre n 0 (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
.

Definition solver_partial_solve_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth n okpre_values 0) <> 0)) (PreH2 : (i < 1)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = ((n + 1 ) - i ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values (i + 1 ) suf_values oksuf_values )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
|--
  “ ((Znth n okpre_values 0) <> 0) ”
  &&  “ (i < 1) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = ((n + 1 ) - i )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = ((n + 1 ) - i )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values (i + 1 ) suf_values oksuf_values ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength Z) (suf_values)))) -> ((((-1000000000) * ((n - i ) - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * ((n - i ) - q ) )))) ”
  &&  (((pre + (n * sizeof(INT64)))) # Int64  |-> (Znth n pre_values 0))
  **  (Int64Array.missing_i pre n 0 (n + 1 ) pre_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.seg_shape suf 0 (i + 1 ) )
  **  (Int64Array.seg suf (i + 1 ) (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 (i + 1 ) )
  **  (CharArray.seg oksuf (i + 1 ) (n + 2 ) oksuf_values )
.

Definition solver_partial_solve_wit_19 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH12 : (PrefixResidualState values pre_values okpre_values )) (PreH13 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH14 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH15 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values oksuf_values ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) )))) ”
  &&  (((okpre + ((i - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (i - 1 ) okpre_values 0))
  **  (CharArray.missing_i okpre (i - 1 ) 0 (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
.

Definition solver_partial_solve_wit_20 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH13 : (PrefixResidualState values pre_values okpre_values )) (PreH14 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH15 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
|--
  “ ((Znth (i - 1 ) okpre_values 0) <> 0) ”
  &&  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values oksuf_values ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) )))) ”
  &&  (((oksuf + ((i + 2 ) * sizeof(CHAR)))) # Char  |-> (Znth ((i + 2 ) - 1 ) oksuf_values 0))
  **  (CharArray.missing_i oksuf (i + 2 ) 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
.

Definition solver_partial_solve_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0) ”
  &&  “ ((Znth (i - 1 ) okpre_values 0) <> 0) ”
  &&  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values oksuf_values ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) )))) ”
  &&  (((a + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i + 1 ) ((@cons Z) (0) (values)) 0))
  **  (Int64Array.missing_i a (i + 1 ) 0 (n + 1 ) ((@cons Z) (0) (values)) )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
.

Definition solver_partial_solve_wit_22 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH2 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH14 : (PrefixResidualState values pre_values okpre_values )) (PreH15 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH16 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0) ”
  &&  “ ((Znth (i - 1 ) okpre_values 0) <> 0) ”
  &&  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values oksuf_values ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) )))) ”
  &&  (((pre + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i - 1 ) pre_values 0))
  **  (Int64Array.missing_i pre (i - 1 ) 0 (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
.

Definition solver_partial_solve_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH2 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH3 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH12 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH15 : (PrefixResidualState values pre_values okpre_values )) (PreH16 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH17 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH19 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full pre (n + 1 ) pre_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0) ”
  &&  “ ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0) ”
  &&  “ ((Znth (i - 1 ) okpre_values 0) <> 0) ”
  &&  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values oksuf_values ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) )))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i ((@cons Z) (0) (values)) 0))
  **  (Int64Array.missing_i a i 0 (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
.

Definition solver_partial_solve_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (pre: Z) (suf: Z) (okpre: Z) (oksuf: Z) (pre_values: (@list Z)) (okpre_values: (@list Z)) (suf_values: (@list Z)) (oksuf_values: (@list Z)) (i: Z)  (PreH1 : (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0)) (PreH2 : (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0)) (PreH3 : ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0)) (PreH4 : ((Znth (i - 1 ) okpre_values 0) <> 0)) (PreH5 : (i < n)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (pre_values)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (okpre_values)) = (n + 1 ))) (PreH14 : (((@Zlength Z) (suf_values)) = (n + 1 ))) (PreH15 : (((@Zlength Z) (oksuf_values)) = (n + 1 ))) (PreH16 : (PrefixResidualState values pre_values okpre_values )) (PreH17 : (SuffixResidualState values 1 suf_values oksuf_values )) (PreH18 : (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k ))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) ))))),
  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (Int64Array.seg suf 1 (n + 2 ) suf_values )
  **  (CharArray.seg_shape oksuf 0 1 )
|--
  “ (((Znth i ((@cons Z) (0) (values)) 0) - ((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) ) >= 0) ”
  &&  “ (((Znth (i + 1 ) ((@cons Z) (0) (values)) 0) - (Znth (i - 1 ) pre_values 0) ) >= 0) ”
  &&  “ ((Znth ((i + 2 ) - 1 ) oksuf_values 0) <> 0) ”
  &&  “ ((Znth (i - 1 ) okpre_values 0) <> 0) ”
  &&  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (pre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (okpre_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (suf_values)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (oksuf_values)) = (n + 1 )) ”
  &&  “ (PrefixResidualState values pre_values okpre_values ) ”
  &&  “ (SuffixResidualState values 1 suf_values oksuf_values ) ”
  &&  “ (CheckedSwapPrefix values pre_values suf_values okpre_values oksuf_values i ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((((-1000000000) * k ) <= (Znth k pre_values 0)) /\ ((Znth k pre_values 0) <= (1000000000 * k )))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= n)) -> ((((-1000000000) * (n - q ) ) <= (Znth q suf_values 0)) /\ ((Znth q suf_values 0) <= (1000000000 * (n - q ) )))) ”
  &&  (((suf + ((i + 2 ) * sizeof(INT64)))) # Int64  |-> (Znth ((i + 2 ) - 1 ) suf_values 0))
  **  (Int64Array.missing_i suf (i + 2 ) 1 (n + 2 ) suf_values )
  **  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full pre (n + 1 ) pre_values )
  **  (CharArray.seg oksuf 1 (n + 2 ) oksuf_values )
  **  (CharArray.full okpre (n + 1 ) okpre_values )
  **  (Int64Array.seg_shape suf 0 1 )
  **  (CharArray.seg_shape oksuf 0 1 )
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
Axiom proof_of_solver_safety_wit_63 : solver_safety_wit_63.
Axiom proof_of_solver_safety_wit_64 : solver_safety_wit_64.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Axiom proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4.
Axiom proof_of_solver_entail_wit_12_5 : solver_entail_wit_12_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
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

End VC_Correct.
