From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i8;  * i32; i32;  * i8], void)%ctype :=
  fun F =>
ALL (missing: (@list Z)),
ALL (known_questions: (Z -> Prop)),
ALL (known_flags: (@list Z)),
HoareFun ([i32;  * i8;  * i32; i32;  * i8], void)%ctype
  (fun '((_ as n), ((_ as known), ((_ as a), ((_ as m), (_ as res))))) =>
  (“ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n))) ”
  &&  “ forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )))
  (fun '((_ as n), ((_ as known), ((_ as a), ((_ as m), (_ as res))))) (_ : unit) =>
  (EX (out: (@list Z))  (result_bytes: (@list Z)) ,
  “ (Spec n missing known_questions out ) ”
  &&  “ (ResultStringBridge out result_bytes ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res (m + 1 ) result_bytes )))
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
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z)  (PreH1 : (Pre n missing known_questions )) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH7 : forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n)))) (PreH8 : (m = ((@Zlength Z) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "only" ) )) # Int  |->_)
  **  ((( &( "unknown" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z)  (PreH1 : (Pre n missing known_questions )) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH7 : forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n)))) (PreH8 : (m = ((@Zlength Z) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "unknown" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z)  (PreH1 : (Pre n missing known_questions )) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH7 : forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n)))) (PreH8 : (m = ((@Zlength Z) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "only" ) )) # Int  |-> 0)
  **  ((( &( "unknown" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) = 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ ((unknown + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (unknown + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) = 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) = 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "unknown" ) )) # Int  |-> (unknown + 1 ))
  **  ((( &( "only" ) )) # Int  |-> q)
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) = 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "unknown" ) )) # Int  |-> (unknown + 1 ))
  **  ((( &( "only" ) )) # Int  |-> q)
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) <> 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) <> 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : (q > n)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1 ))) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= (q - 1 ))) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH17 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown = 0)) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH19 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown = 0)) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH19 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown <> 1)) (PreH2 : (unknown <> 0)) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions )) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH10 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH11 : (m = ((@Zlength Z) (missing)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : (0 <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH20 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown <> 1)) (PreH2 : (unknown <> 0)) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions )) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH10 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH11 : (m = ((@Zlength Z) (missing)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : (0 <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH20 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) <> only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) <> only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (i < m)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown <> 0)) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH19 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (IntArray.full a m missing )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_22 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown = 0)) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH19 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_23 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown <> 1)) (PreH2 : (unknown <> 0)) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions )) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH10 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH11 : (m = ((@Zlength Z) (missing)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : (0 <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH20 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition solver_safety_wit_24 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) <> only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (IntArray.full a m missing )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition solver_safety_wit_25 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "known" ) )) # Ptr  |-> known)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "unknown" ) )) # Int  |-> unknown)
  **  ((( &( "only" ) )) # Int  |-> only)
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z)  (PreH1 : (Pre n missing known_questions )) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH7 : forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n)))) (PreH8 : (m = ((@Zlength Z) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (1 - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions 1 0 0 ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z)  (PreH1 : (Pre n missing known_questions )) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH7 : forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n)))) (PreH8 : (m = ((@Zlength Z) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  “ (UnknownPrefixSummary n known_questions 1 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z)  (PreH1 : (Pre n missing known_questions )) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH7 : forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n)))) (PreH8 : (m = ((@Zlength Z) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags )),
  (UnknownPrefixSummary n known_questions 1 0 0 )
.

Definition solver_entail_wit_2_1 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) = 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (unknown + 1 )) ”
  &&  “ ((unknown + 1 ) <= ((q + 1 ) - 1 )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (q + 1 ) (unknown + 1 ) q ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) = 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  “ (UnknownPrefixSummary n known_questions (q + 1 ) (unknown + 1 ) q ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) = 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (UnknownPrefixSummary n known_questions (q + 1 ) (unknown + 1 ) q )
.

Definition solver_entail_wit_2_2 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) <> 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= ((q + 1 ) - 1 )) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (q + 1 ) unknown only ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) <> 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  “ (UnknownPrefixSummary n known_questions (q + 1 ) unknown only ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth q known_flags 0) <> 0)) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1 ))) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= (q - 1 ))) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (UnknownPrefixSummary n known_questions (q + 1 ) unknown only )
.

Definition solver_entail_wit_3 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : (q > n)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1 ))) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= (q - 1 ))) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH17 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  EX (out: (@list Z))  (result_bytes: (@list Z)) ,
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions 0 out result_bytes ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res 0 result_bytes )
  **  (CharArray.undef_seg res 0 (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : (q > n)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1 ))) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= (q - 1 ))) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH17 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  EX (out: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (missing))) ”
  &&  “ (unknown <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions 0 out (@nil Z) ) ”
  &&  emp
).

Definition solver_entail_wit_4_1 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  (CharArray.full known (n + 1 ) known_flags )
|--
  EX (out_2: (@list Z))  (result_bytes_2: (@list Z)) ,
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 result_bytes_2 ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res (i + 1 ) result_bytes_2 )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  EX (out_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (missing))) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_4_2 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown = 0)) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH19 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
|--
  EX (out_2: (@list Z))  (result_bytes_2: (@list Z)) ,
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 result_bytes_2 ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res (i + 1 ) result_bytes_2 )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown = 0)) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH19 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  EX (out_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (missing))) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 ((@app Z) (result_bytes) (((@cons Z) (49) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_4_3 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown <> 1)) (PreH2 : (unknown <> 0)) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions )) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH10 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH11 : (m = ((@Zlength Z) (missing)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : (0 <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH20 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
|--
  EX (out_2: (@list Z))  (result_bytes_2: (@list Z)) ,
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 result_bytes_2 ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res (i + 1 ) result_bytes_2 )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown <> 1)) (PreH2 : (unknown <> 0)) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions )) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH10 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH11 : (m = ((@Zlength Z) (missing)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : (0 <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH20 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  EX (out_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (missing))) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_4_4 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) <> only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  (CharArray.full known (n + 1 ) known_flags )
|--
  EX (out_2: (@list Z))  (result_bytes_2: (@list Z)) ,
  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 result_bytes_2 ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res (i + 1 ) result_bytes_2 )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) <> only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  TT && emp 
|--
  EX (out_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (missing))) ”
  &&  “ (ResultPrefix n missing known_questions (i + 1 ) out_2 ((@app Z) (result_bytes) (((@cons Z) (48) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_return_wit_1 :=
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
|--
  EX (out_2: (@list Z))  (result_bytes_2: (@list Z)) ,
  “ (Spec n missing known_questions out_2 ) ”
  &&  “ (ResultStringBridge out_2 result_bytes_2 ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res (m + 1 ) result_bytes_2 )
) \/
(
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full res (i + 1 ) ((@app Z) (result_bytes) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (out_2: (@list Z))  (result_bytes_2: (@list Z)) ,
  “ (Spec n missing known_questions out_2 ) ”
  &&  “ (ResultStringBridge out_2 result_bytes_2 ) ”
  &&  (CharArray.full res (m + 1 ) result_bytes_2 )
).

Definition solver_partial_solve_wit_1 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (q: Z) (unknown: Z) (only: Z)  (PreH1 : (q <= n)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1 ))) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= (q - 1 ))) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only )) (PreH17 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
|--
  “ (q <= n) ”
  &&  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (n + 1 )) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= (q - 1 )) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions q unknown only ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (((known + (q * sizeof(CHAR)))) # Char  |-> (Znth q known_flags 0))
  **  (CharArray.missing_i known q 0 (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown = 1)) (PreH2 : (unknown <> 0)) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions )) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH10 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH11 : (m = ((@Zlength Z) (missing)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : (0 <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH20 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (unknown = 1) ”
  &&  “ (unknown <> 0) ”
  &&  “ (i < m) ”
  &&  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions i out result_bytes ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i missing 0))
  **  (IntArray.missing_i a i 0 m missing )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (IntArray.full a m missing )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ ((Znth i missing 0) = only) ”
  &&  “ (unknown = 1) ”
  &&  “ (unknown <> 0) ”
  &&  “ (i < m) ”
  &&  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions i out result_bytes ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (CharArray.full res i result_bytes )
.

Definition solver_partial_solve_wit_4 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown = 0)) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions )) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH9 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH10 : (m = ((@Zlength Z) (missing)))) (PreH11 : (0 <= i)) (PreH12 : (i <= m)) (PreH13 : (0 <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : (0 <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH19 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (unknown = 0) ”
  &&  “ (i < m) ”
  &&  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions i out result_bytes ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
.

Definition solver_partial_solve_wit_5 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (unknown <> 1)) (PreH2 : (unknown <> 0)) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions )) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH10 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH11 : (m = ((@Zlength Z) (missing)))) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (0 <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : (0 <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH20 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (unknown <> 1) ”
  &&  “ (unknown <> 0) ”
  &&  “ (i < m) ”
  &&  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions i out result_bytes ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
.

Definition solver_partial_solve_wit_6 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : ((Znth i missing 0) <> only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown <> 0)) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions )) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH11 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH12 : (m = ((@Zlength Z) (missing)))) (PreH13 : (0 <= i)) (PreH14 : (i <= m)) (PreH15 : (0 <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : (0 <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH21 : (KnownFlagsBridge n known_questions known_flags )),
  (IntArray.full a m missing )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ ((Znth i missing 0) <> only) ”
  &&  “ (unknown = 1) ”
  &&  “ (unknown <> 0) ”
  &&  “ (i < m) ”
  &&  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions i out result_bytes ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg res (i + 1 ) (m + 1 ) )
  **  (IntArray.full a m missing )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (CharArray.full res i result_bytes )
.

Definition solver_partial_solve_wit_7 :=
forall (missing: (@list Z)) (known_questions: (Z -> Prop)) (known_flags: (@list Z)) (n: Z) (known: Z) (a: Z) (m: Z) (res: Z) (out: (@list Z)) (result_bytes: (@list Z)) (i: Z) (unknown: Z) (only: Z)  (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions )) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n)))) (PreH8 : forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n)))) (PreH9 : (m = ((@Zlength Z) (missing)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : (0 <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1 ) unknown only )) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes )) (PreH18 : (KnownFlagsBridge n known_questions known_flags )),
  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
  **  (CharArray.undef_seg res i (m + 1 ) )
|--
  “ (i >= m) ”
  &&  “ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < m)) -> ((1 <= (Znth j missing 0)) /\ ((Znth j missing 0) <= n))) ”
  &&  “ forall (x : Z), ((known_questions x ) -> ((1 <= x) /\ (x <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (0 <= unknown) ”
  &&  “ (unknown <= n) ”
  &&  “ (0 <= only) ”
  &&  “ (only <= n) ”
  &&  “ (UnknownPrefixSummary n known_questions (n + 1 ) unknown only ) ”
  &&  “ (ResultPrefix n missing known_questions i out result_bytes ) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (((res + (m * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i res m i (m + 1 ) )
  **  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res i result_bytes )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
