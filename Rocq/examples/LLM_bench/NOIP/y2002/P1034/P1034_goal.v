From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1034 Require Import P1034_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1034 Require Import P1034_c_program_spec.
Import P1034_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.
Local Open Scope sac_scope.

(*----- Function p1034_bound -----*)

Definition p1034_bound_safety_wit_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (0 <= len)) (PreH4 : (len <= n)) (PreH5 : (0 <= group)) (PreH6 : (group < 4)) (PreH7 : (0 <= lower)) (PreH8 : (lower <= 1)) (PreH9 : ((@Forall Z) (Z.le (0)) coords )) (PreH10 : ((@Forall Z) (Z.ge (500)) coords )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_bound_safety_wit_2 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (501 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 501) ”
.

Definition p1034_bound_safety_wit_3 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p1034_bound_safety_wit_4 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_bound_safety_wit_5 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result" ) )) # Int  |-> 501)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_bound_safety_wit_6 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result" ) )) # Int  |-> (-1))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_bound_safety_wit_7 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i tags 0) = group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= group)) (PreH10 : (group < 4)) (PreH11 : (0 <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> (0 <= result))) (PreH16 : ((lower = 0) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result )) (PreH18 : ((@Forall Z) (Z.le (0)) coords )) (PreH19 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  ((( &( "value" ) )) # Int  |-> (Znth i coords 0))
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_bound_safety_wit_8 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) < result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> (Znth i coords 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1034_bound_safety_wit_9 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) < result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> (Znth i coords 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_bound_safety_wit_10 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) >= result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1034_bound_safety_wit_11 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) >= result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_bound_safety_wit_12 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result < (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> (Znth i coords 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1034_bound_safety_wit_13 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result < (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> (Znth i coords 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_bound_safety_wit_14 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result >= (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1034_bound_safety_wit_15 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result >= (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_bound_safety_wit_16 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i tags 0) <> group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= group)) (PreH10 : (group < 4)) (PreH11 : (0 <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> (0 <= result))) (PreH16 : ((lower = 0) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result )) (PreH18 : ((@Forall Z) (Z.le (0)) coords )) (PreH19 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full a n coords )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p1034_bound_safety_wit_17 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i tags 0) <> group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= group)) (PreH10 : (group < 4)) (PreH11 : (0 <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> (0 <= result))) (PreH16 : ((lower = 0) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result )) (PreH18 : ((@Forall Z) (Z.le (0)) coords )) (PreH19 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full labels n tags )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  (IntArray.full a n coords )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_bound_entail_wit_1_1 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= 501) ”
  &&  “ (501 <= 501) ”
  &&  “ ((lower = 1) -> (0 <= 501)) ”
  &&  “ ((lower = 0) -> (501 <= 500)) ”
  &&  “ (GroupBound coords tags 0 group lower 501 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags 0 group lower 501 ) ”
  &&  emp
).

Definition p1034_bound_entail_wit_1_1_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags 0 group lower 501 )
.

Definition p1034_bound_entail_wit_1_2 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) <= 501) ”
  &&  “ ((lower = 1) -> (0 <= (-1))) ”
  &&  “ ((lower = 0) -> ((-1) <= 500)) ”
  &&  “ (GroupBound coords tags 0 group lower (-1) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags 0 group 0 (-1) ) ”
  &&  emp
).

Definition p1034_bound_entail_wit_1_2_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z)  (PreH1 : (lower = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= group)) (PreH7 : (group < 4)) (PreH8 : (0 <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Z) (Z.le (0)) coords )) (PreH11 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags 0 group 0 (-1) )
.

Definition p1034_bound_entail_wit_2_1 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) < result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= (Znth i coords 0)) ”
  &&  “ ((Znth i coords 0) <= 501) ”
  &&  “ ((lower = 1) -> (0 <= (Znth i coords 0))) ”
  &&  “ ((lower = 0) -> ((Znth i coords 0) <= 500)) ”
  &&  “ (GroupBound coords tags (i + 1 ) group lower (Znth i coords 0) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) < result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1 ) group lower (Znth i coords 0) ) ”
  &&  “ ((lower = 1) -> (0 <= (Znth i coords 0))) ”
  &&  “ ((-1) <= (Znth i coords 0)) ”
  &&  emp
).

Definition p1034_bound_entail_wit_2_1_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) < result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags (i + 1 ) group lower (Znth i coords 0) )
.

Definition p1034_bound_entail_wit_2_1_split_goal_2 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) < result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  ((lower = 1) -> (0 <= (Znth i coords 0)))
.

Definition p1034_bound_entail_wit_2_1_split_goal_3 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) < result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  ((-1) <= (Znth i coords 0))
.

Definition p1034_bound_entail_wit_2_2 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) >= result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= result) ”
  &&  “ (result <= 501) ”
  &&  “ ((lower = 1) -> (0 <= result)) ”
  &&  “ ((lower = 0) -> (result <= 500)) ”
  &&  “ (GroupBound coords tags (i + 1 ) group lower result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) >= result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1 ) group lower result ) ”
  &&  emp
).

Definition p1034_bound_entail_wit_2_2_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i coords 0) >= result)) (PreH2 : (lower <> 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags (i + 1 ) group lower result )
.

Definition p1034_bound_entail_wit_2_3 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result < (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= (Znth i coords 0)) ”
  &&  “ ((Znth i coords 0) <= 501) ”
  &&  “ ((lower = 1) -> (0 <= (Znth i coords 0))) ”
  &&  “ ((lower = 0) -> ((Znth i coords 0) <= 500)) ”
  &&  “ (GroupBound coords tags (i + 1 ) group lower (Znth i coords 0) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result < (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1 ) group 0 (Znth i coords 0) ) ”
  &&  “ ((0 = 0) -> ((Znth i coords 0) <= 500)) ”
  &&  “ ((Znth i coords 0) <= 501) ”
  &&  emp
).

Definition p1034_bound_entail_wit_2_3_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result < (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags (i + 1 ) group 0 (Znth i coords 0) )
.

Definition p1034_bound_entail_wit_2_3_split_goal_2 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result < (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  ((0 = 0) -> ((Znth i coords 0) <= 500))
.

Definition p1034_bound_entail_wit_2_3_split_goal_3 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result < (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  ((Znth i coords 0) <= 501)
.

Definition p1034_bound_entail_wit_2_4 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result >= (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= result) ”
  &&  “ (result <= 501) ”
  &&  “ ((lower = 1) -> (0 <= result)) ”
  &&  “ ((lower = 0) -> (result <= 500)) ”
  &&  “ (GroupBound coords tags (i + 1 ) group lower result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result >= (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1 ) group 0 result ) ”
  &&  emp
).

Definition p1034_bound_entail_wit_2_4_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (result >= (Znth i coords 0))) (PreH2 : (lower = 0)) (PreH3 : ((Znth i tags 0) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= group)) (PreH12 : (group < 4)) (PreH13 : (0 <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> (0 <= result))) (PreH18 : ((lower = 0) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result )) (PreH20 : ((@Forall Z) (Z.le (0)) coords )) (PreH21 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags (i + 1 ) group 0 result )
.

Definition p1034_bound_entail_wit_2_5 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i tags 0) <> group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= group)) (PreH10 : (group < 4)) (PreH11 : (0 <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> (0 <= result))) (PreH16 : ((lower = 0) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result )) (PreH18 : ((@Forall Z) (Z.le (0)) coords )) (PreH19 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full labels n tags )
  **  (IntArray.full a n coords )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= result) ”
  &&  “ (result <= 501) ”
  &&  “ ((lower = 1) -> (0 <= result)) ”
  &&  “ ((lower = 0) -> (result <= 500)) ”
  &&  “ (GroupBound coords tags (i + 1 ) group lower result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i tags 0) <> group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= group)) (PreH10 : (group < 4)) (PreH11 : (0 <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> (0 <= result))) (PreH16 : ((lower = 0) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result )) (PreH18 : ((@Forall Z) (Z.le (0)) coords )) (PreH19 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1 ) group lower result ) ”
  &&  emp
).

Definition p1034_bound_entail_wit_2_5_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i tags 0) <> group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= group)) (PreH10 : (group < 4)) (PreH11 : (0 <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> (0 <= result))) (PreH16 : ((lower = 0) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result )) (PreH18 : ((@Forall Z) (Z.le (0)) coords )) (PreH19 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags (i + 1 ) group lower result )
.

Definition p1034_bound_return_wit_1 :=
(
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (i >= len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= group)) (PreH9 : (group < 4)) (PreH10 : (0 <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> (0 <= result))) (PreH15 : ((lower = 0) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result )) (PreH17 : ((@Forall Z) (Z.le (0)) coords )) (PreH18 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (GroupBound coords tags len group lower result ) ”
  &&  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
) \/
(
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (i >= len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= group)) (PreH9 : (group < 4)) (PreH10 : (0 <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> (0 <= result))) (PreH15 : ((lower = 0) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result )) (PreH17 : ((@Forall Z) (Z.le (0)) coords )) (PreH18 : ((@Forall Z) (Z.ge (500)) coords )),
  TT && emp 
|--
  “ (GroupBound coords tags len group lower result ) ”
  &&  emp
).

Definition p1034_bound_return_wit_1_split_goal_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (i >= len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= group)) (PreH9 : (group < 4)) (PreH10 : (0 <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> (0 <= result))) (PreH15 : ((lower = 0) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result )) (PreH17 : ((@Forall Z) (Z.le (0)) coords )) (PreH18 : ((@Forall Z) (Z.ge (500)) coords )),
  (GroupBound coords tags len group lower result )
.

Definition p1034_bound_partial_solve_wit_1 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : (i < len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= group)) (PreH9 : (group < 4)) (PreH10 : (0 <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> (0 <= result))) (PreH15 : ((lower = 0) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result )) (PreH17 : ((@Forall Z) (Z.le (0)) coords )) (PreH18 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full a n coords )
  **  (IntArray.full labels n tags )
|--
  “ (i < len) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= result) ”
  &&  “ (result <= 501) ”
  &&  “ ((lower = 1) -> (0 <= result)) ”
  &&  “ ((lower = 0) -> (result <= 500)) ”
  &&  “ (GroupBound coords tags i group lower result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (((labels + (i * sizeof(INT)))) # Int  |-> (Znth i tags 0))
  **  (IntArray.missing_i labels i 0 n tags )
  **  (IntArray.full a n coords )
.

Definition p1034_bound_partial_solve_wit_2 :=
forall (coords: (@list Z)) (tags: (@list Z)) (a: Z) (labels: Z) (n: Z) (len: Z) (group: Z) (lower: Z) (i: Z) (result: Z)  (PreH1 : ((Znth i tags 0) = group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= group)) (PreH10 : (group < 4)) (PreH11 : (0 <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> (0 <= result))) (PreH16 : ((lower = 0) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result )) (PreH18 : ((@Forall Z) (Z.le (0)) coords )) (PreH19 : ((@Forall Z) (Z.ge (500)) coords )),
  (IntArray.full labels n tags )
  **  (IntArray.full a n coords )
|--
  “ ((Znth i tags 0) = group) ”
  &&  “ (i < len) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= len) ”
  &&  “ (0 <= group) ”
  &&  “ (group < 4) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= 1) ”
  &&  “ ((-1) <= result) ”
  &&  “ (result <= 501) ”
  &&  “ ((lower = 1) -> (0 <= result)) ”
  &&  “ ((lower = 0) -> (result <= 500)) ”
  &&  “ (GroupBound coords tags i group lower result ) ”
  &&  “ ((@Forall Z) (Z.le (0)) coords ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) coords ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i coords 0))
  **  (IntArray.missing_i a i 0 n coords )
  **  (IntArray.full labels n tags )
.

(*----- Function p1034_evaluate -----*)

Definition p1034_evaluate_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (0 <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Z) (Z.le (0)) xs )) (PreH8 : ((@Forall Z) (Z.ge (500)) xs )) (PreH9 : ((@Forall Z) (Z.le (0)) ys )) (PreH10 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "area" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_evaluate_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (0 <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Z) (Z.le (0)) xs )) (PreH8 : ((@Forall Z) (Z.ge (500)) xs )) (PreH9 : ((@Forall Z) (Z.le (0)) ys )) (PreH10 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "g" ) )) # Int  |->_)
  **  ((( &( "area" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_evaluate_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z)  (PreH1 : (g < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g <= k)) (PreH10 : (0 <= area)) (PreH11 : (area <= (250000 * g ))) (PreH12 : (GroupsArea xs ys tags len g area )) (PreH13 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH14 : ((@Forall Z) (Z.le (0)) xs )) (PreH15 : ((@Forall Z) (Z.ge (500)) xs )) (PreH16 : ((@Forall Z) (Z.le (0)) ys )) (PreH17 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "lx" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z)  (PreH1 : (GroupBound xs tags len g 1 retval )) (PreH2 : (g < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= g)) (PreH10 : (g <= k)) (PreH11 : (0 <= area)) (PreH12 : (area <= (250000 * g ))) (PreH13 : (GroupsArea xs ys tags len g area )) (PreH14 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "rx" ) )) # Int  |->_)
  **  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  ((( &( "lx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  (IntArray.full y n ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_evaluate_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z)  (PreH1 : (GroupBound xs tags len g 0 retval_2 )) (PreH2 : (GroupBound xs tags len g 1 retval )) (PreH3 : (g < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (0 <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : (0 <= g)) (PreH11 : (g <= k)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : ((@Forall Z) (Z.le (0)) xs )) (PreH17 : ((@Forall Z) (Z.ge (500)) xs )) (PreH18 : ((@Forall Z) (Z.le (0)) ys )) (PreH19 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "ly" ) )) # Int  |->_)
  **  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  ((( &( "rx" ) )) # Int  |-> retval_2)
  **  ((( &( "lx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (GroupBound ys tags len g 1 retval_3 )) (PreH2 : (GroupBound xs tags len g 0 retval_2 )) (PreH3 : (GroupBound xs tags len g 1 retval )) (PreH4 : (g < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : (0 <= g)) (PreH12 : (g <= k)) (PreH13 : (0 <= area)) (PreH14 : (area <= (250000 * g ))) (PreH15 : (GroupsArea xs ys tags len g area )) (PreH16 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "ty" ) )) # Int  |->_)
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "ly" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "rx" ) )) # Int  |-> retval_2)
  **  ((( &( "lx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> area)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_evaluate_safety_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "h" ) )) # Int  |->_)
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "ty" ) )) # Int  |-> retval_4)
  **  ((( &( "ly" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "rx" ) )) # Int  |-> retval_2)
  **  ((( &( "lx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> area)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_evaluate_safety_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h < g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "hlx" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z)  (PreH1 : (GroupBound xs tags len h 1 retval )) (PreH2 : (h < g)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= g)) (PreH10 : (g < k)) (PreH11 : (0 <= h)) (PreH12 : (h <= g)) (PreH13 : (0 <= area)) (PreH14 : (area <= (250000 * g ))) (PreH15 : (GroupsArea xs ys tags len g area )) (PreH16 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH17 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH18 : (GroupBound xs tags len g 1 lx )) (PreH19 : (GroupBound xs tags len g 0 rx )) (PreH20 : (GroupBound ys tags len g 1 ly )) (PreH21 : (GroupBound ys tags len g 0 ty )) (PreH22 : (0 <= lx)) (PreH23 : (lx <= rx)) (PreH24 : (rx <= 500)) (PreH25 : (0 <= ly)) (PreH26 : (ly <= 501)) (PreH27 : ((-1) <= ty)) (PreH28 : (ty <= 500)) (PreH29 : ((@Forall Z) (Z.le (0)) xs )) (PreH30 : ((@Forall Z) (Z.ge (500)) xs )) (PreH31 : ((@Forall Z) (Z.le (0)) ys )) (PreH32 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "hrx" ) )) # Int  |->_)
  **  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full y n ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_evaluate_safety_wit_10 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z)  (PreH1 : (GroupBound xs tags len h 0 retval_2 )) (PreH2 : (GroupBound xs tags len h 1 retval )) (PreH3 : (h < g)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (0 <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : (0 <= g)) (PreH11 : (g < k)) (PreH12 : (0 <= h)) (PreH13 : (h <= g)) (PreH14 : (0 <= area)) (PreH15 : (area <= (250000 * g ))) (PreH16 : (GroupsArea xs ys tags len g area )) (PreH17 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH19 : (GroupBound xs tags len g 1 lx )) (PreH20 : (GroupBound xs tags len g 0 rx )) (PreH21 : (GroupBound ys tags len g 1 ly )) (PreH22 : (GroupBound ys tags len g 0 ty )) (PreH23 : (0 <= lx)) (PreH24 : (lx <= rx)) (PreH25 : (rx <= 500)) (PreH26 : (0 <= ly)) (PreH27 : (ly <= 501)) (PreH28 : ((-1) <= ty)) (PreH29 : (ty <= 500)) (PreH30 : ((@Forall Z) (Z.le (0)) xs )) (PreH31 : ((@Forall Z) (Z.ge (500)) xs )) (PreH32 : ((@Forall Z) (Z.le (0)) ys )) (PreH33 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "hby" ) )) # Int  |->_)
  **  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_11 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (GroupBound ys tags len h 1 retval_3 )) (PreH2 : (GroupBound xs tags len h 0 retval_2 )) (PreH3 : (GroupBound xs tags len h 1 retval )) (PreH4 : (h < g)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : (0 <= g)) (PreH12 : (g < k)) (PreH13 : (0 <= h)) (PreH14 : (h <= g)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH20 : (GroupBound xs tags len g 1 lx )) (PreH21 : (GroupBound xs tags len g 0 rx )) (PreH22 : (GroupBound ys tags len g 1 ly )) (PreH23 : (GroupBound ys tags len g 0 ty )) (PreH24 : (0 <= lx)) (PreH25 : (lx <= rx)) (PreH26 : (rx <= 500)) (PreH27 : (0 <= ly)) (PreH28 : (ly <= 501)) (PreH29 : ((-1) <= ty)) (PreH30 : (ty <= 500)) (PreH31 : ((@Forall Z) (Z.le (0)) xs )) (PreH32 : ((@Forall Z) (Z.ge (500)) xs )) (PreH33 : ((@Forall Z) (Z.le (0)) ys )) (PreH34 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "hty" ) )) # Int  |->_)
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_evaluate_safety_wit_12 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ (250001 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 250001) ”
.

Definition p1034_evaluate_safety_wit_13 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h 0 retval_4 )) (PreH6 : (GroupBound ys tags len h 1 retval_3 )) (PreH7 : (GroupBound xs tags len h 0 retval_2 )) (PreH8 : (GroupBound xs tags len h 1 retval )) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : (0 <= g)) (PreH17 : (g < k)) (PreH18 : (0 <= h)) (PreH19 : (h <= g)) (PreH20 : (0 <= area)) (PreH21 : (area <= (250000 * g ))) (PreH22 : (GroupsArea xs ys tags len g area )) (PreH23 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH24 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH25 : (GroupBound xs tags len g 1 lx )) (PreH26 : (GroupBound xs tags len g 0 rx )) (PreH27 : (GroupBound ys tags len g 1 ly )) (PreH28 : (GroupBound ys tags len g 0 ty )) (PreH29 : (0 <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : (0 <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Z) (Z.le (0)) xs )) (PreH37 : ((@Forall Z) (Z.ge (500)) xs )) (PreH38 : ((@Forall Z) (Z.le (0)) ys )) (PreH39 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition p1034_evaluate_safety_wit_14 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h 0 retval_4 )) (PreH6 : (GroupBound ys tags len h 1 retval_3 )) (PreH7 : (GroupBound xs tags len h 0 retval_2 )) (PreH8 : (GroupBound xs tags len h 1 retval )) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : (0 <= g)) (PreH17 : (g < k)) (PreH18 : (0 <= h)) (PreH19 : (h <= g)) (PreH20 : (0 <= area)) (PreH21 : (area <= (250000 * g ))) (PreH22 : (GroupsArea xs ys tags len g area )) (PreH23 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH24 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH25 : (GroupBound xs tags len g 1 lx )) (PreH26 : (GroupBound xs tags len g 0 rx )) (PreH27 : (GroupBound ys tags len g 1 ly )) (PreH28 : (GroupBound ys tags len g 0 ty )) (PreH29 : (0 <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : (0 <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Z) (Z.le (0)) xs )) (PreH37 : ((@Forall Z) (Z.ge (500)) xs )) (PreH38 : ((@Forall Z) (Z.le (0)) ys )) (PreH39 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_15 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h 0 retval_4 )) (PreH4 : (GroupBound ys tags len h 1 retval_3 )) (PreH5 : (GroupBound xs tags len h 0 retval_2 )) (PreH6 : (GroupBound xs tags len h 1 retval )) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : (0 <= g)) (PreH15 : (g < k)) (PreH16 : (0 <= h)) (PreH17 : (h <= g)) (PreH18 : (0 <= area)) (PreH19 : (area <= (250000 * g ))) (PreH20 : (GroupsArea xs ys tags len g area )) (PreH21 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH23 : (GroupBound xs tags len g 1 lx )) (PreH24 : (GroupBound xs tags len g 0 rx )) (PreH25 : (GroupBound ys tags len g 1 ly )) (PreH26 : (GroupBound ys tags len g 0 ty )) (PreH27 : (0 <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : (0 <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Z) (Z.le (0)) xs )) (PreH35 : ((@Forall Z) (Z.ge (500)) xs )) (PreH36 : ((@Forall Z) (Z.le (0)) ys )) (PreH37 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition p1034_evaluate_safety_wit_16 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h 0 retval_4 )) (PreH4 : (GroupBound ys tags len h 1 retval_3 )) (PreH5 : (GroupBound xs tags len h 0 retval_2 )) (PreH6 : (GroupBound xs tags len h 1 retval )) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : (0 <= g)) (PreH15 : (g < k)) (PreH16 : (0 <= h)) (PreH17 : (h <= g)) (PreH18 : (0 <= area)) (PreH19 : (area <= (250000 * g ))) (PreH20 : (GroupsArea xs ys tags len g area )) (PreH21 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH23 : (GroupBound xs tags len g 1 lx )) (PreH24 : (GroupBound xs tags len g 0 rx )) (PreH25 : (GroupBound ys tags len g 1 ly )) (PreH26 : (GroupBound ys tags len g 0 ty )) (PreH27 : (0 <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : (0 <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Z) (Z.le (0)) xs )) (PreH35 : ((@Forall Z) (Z.ge (500)) xs )) (PreH36 : ((@Forall Z) (Z.le (0)) ys )) (PreH37 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_17 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h 0 retval_4 )) (PreH3 : (GroupBound ys tags len h 1 retval_3 )) (PreH4 : (GroupBound xs tags len h 0 retval_2 )) (PreH5 : (GroupBound xs tags len h 1 retval )) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g < k)) (PreH15 : (0 <= h)) (PreH16 : (h <= g)) (PreH17 : (0 <= area)) (PreH18 : (area <= (250000 * g ))) (PreH19 : (GroupsArea xs ys tags len g area )) (PreH20 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH22 : (GroupBound xs tags len g 1 lx )) (PreH23 : (GroupBound xs tags len g 0 rx )) (PreH24 : (GroupBound ys tags len g 1 ly )) (PreH25 : (GroupBound ys tags len g 0 ty )) (PreH26 : (0 <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : (0 <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Z) (Z.le (0)) xs )) (PreH34 : ((@Forall Z) (Z.ge (500)) xs )) (PreH35 : ((@Forall Z) (Z.le (0)) ys )) (PreH36 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition p1034_evaluate_safety_wit_18 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h 0 retval_4 )) (PreH3 : (GroupBound ys tags len h 1 retval_3 )) (PreH4 : (GroupBound xs tags len h 0 retval_2 )) (PreH5 : (GroupBound xs tags len h 1 retval )) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g < k)) (PreH15 : (0 <= h)) (PreH16 : (h <= g)) (PreH17 : (0 <= area)) (PreH18 : (area <= (250000 * g ))) (PreH19 : (GroupsArea xs ys tags len g area )) (PreH20 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH22 : (GroupBound xs tags len g 1 lx )) (PreH23 : (GroupBound xs tags len g 0 rx )) (PreH24 : (GroupBound ys tags len g 1 ly )) (PreH25 : (GroupBound ys tags len g 0 ty )) (PreH26 : (0 <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : (0 <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Z) (Z.le (0)) xs )) (PreH34 : ((@Forall Z) (Z.ge (500)) xs )) (PreH35 : ((@Forall Z) (Z.le (0)) ys )) (PreH36 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_19 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h 0 retval_4 )) (PreH5 : (GroupBound ys tags len h 1 retval_3 )) (PreH6 : (GroupBound xs tags len h 0 retval_2 )) (PreH7 : (GroupBound xs tags len h 1 retval )) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : (0 <= g)) (PreH16 : (g < k)) (PreH17 : (0 <= h)) (PreH18 : (h <= g)) (PreH19 : (0 <= area)) (PreH20 : (area <= (250000 * g ))) (PreH21 : (GroupsArea xs ys tags len g area )) (PreH22 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH24 : (GroupBound xs tags len g 1 lx )) (PreH25 : (GroupBound xs tags len g 0 rx )) (PreH26 : (GroupBound ys tags len g 1 ly )) (PreH27 : (GroupBound ys tags len g 0 ty )) (PreH28 : (0 <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : (0 <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Z) (Z.le (0)) xs )) (PreH36 : ((@Forall Z) (Z.ge (500)) xs )) (PreH37 : ((@Forall Z) (Z.le (0)) ys )) (PreH38 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition p1034_evaluate_safety_wit_20 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h 0 retval_4 )) (PreH5 : (GroupBound ys tags len h 1 retval_3 )) (PreH6 : (GroupBound xs tags len h 0 retval_2 )) (PreH7 : (GroupBound xs tags len h 1 retval )) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : (0 <= g)) (PreH16 : (g < k)) (PreH17 : (0 <= h)) (PreH18 : (h <= g)) (PreH19 : (0 <= area)) (PreH20 : (area <= (250000 * g ))) (PreH21 : (GroupsArea xs ys tags len g area )) (PreH22 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH24 : (GroupBound xs tags len g 1 lx )) (PreH25 : (GroupBound xs tags len g 0 rx )) (PreH26 : (GroupBound ys tags len g 1 ly )) (PreH27 : (GroupBound ys tags len g 0 ty )) (PreH28 : (0 <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : (0 <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Z) (Z.le (0)) xs )) (PreH36 : ((@Forall Z) (Z.ge (500)) xs )) (PreH37 : ((@Forall Z) (Z.le (0)) ys )) (PreH38 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_21 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ ((h + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h + 1 )) ”
.

Definition p1034_evaluate_safety_wit_22 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "hty" ) )) # Int  |-> retval_4)
  **  ((( &( "hby" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "hrx" ) )) # Int  |-> retval_2)
  **  ((( &( "hlx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_23 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((area + ((rx - lx ) * (ty - ly ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (area + ((rx - lx ) * (ty - ly ) ) )) ”
.

Definition p1034_evaluate_safety_wit_24 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (((rx - lx ) * (ty - ly ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((rx - lx ) * (ty - ly ) )) ”
.

Definition p1034_evaluate_safety_wit_25 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((ty - ly ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ty - ly )) ”
.

Definition p1034_evaluate_safety_wit_26 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "area" ) )) # Int  |-> area)
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((rx - lx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rx - lx )) ”
.

Definition p1034_evaluate_safety_wit_27 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> (area + ((rx - lx ) * (ty - ly ) ) ))
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((g + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (g + 1 )) ”
.

Definition p1034_evaluate_safety_wit_28 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> (area + ((rx - lx ) * (ty - ly ) ) ))
  **  ((( &( "lx" ) )) # Int  |-> lx)
  **  ((( &( "rx" ) )) # Int  |-> rx)
  **  ((( &( "ly" ) )) # Int  |-> ly)
  **  ((( &( "ty" ) )) # Int  |-> ty)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_safety_wit_29 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "ty" ) )) # Int  |-> retval_4)
  **  ((( &( "ly" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "rx" ) )) # Int  |-> retval_2)
  **  ((( &( "lx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> area)
|--
  “ ((g + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (g + 1 )) ”
.

Definition p1034_evaluate_safety_wit_30 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  ((( &( "ty" ) )) # Int  |-> retval_4)
  **  ((( &( "ly" ) )) # Int  |-> retval_3)
  **  (IntArray.full x n xs )
  **  ((( &( "rx" ) )) # Int  |-> retval_2)
  **  ((( &( "lx" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "g" ) )) # Int  |-> g)
  **  ((( &( "area" ) )) # Int  |-> area)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_evaluate_entail_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (0 <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Z) (Z.le (0)) xs )) (PreH8 : ((@Forall Z) (Z.ge (500)) xs )) (PreH9 : ((@Forall Z) (Z.le (0)) ys )) (PreH10 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (250000 * 0 )) ”
  &&  “ (GroupsArea xs ys tags len 0 0 ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < 0)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (0 <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Z) (Z.le (0)) xs )) (PreH8 : ((@Forall Z) (Z.ge (500)) xs )) (PreH9 : ((@Forall Z) (Z.le (0)) ys )) (PreH10 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < 0)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ (GroupsArea xs ys tags len 0 0 ) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (0 <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Z) (Z.le (0)) xs )) (PreH8 : ((@Forall Z) (Z.ge (500)) xs )) (PreH9 : ((@Forall Z) (Z.le (0)) ys )) (PreH10 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < 0)) -> (GroupSeparated xs ys tags len u v ))
.

Definition p1034_evaluate_entail_wit_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (0 <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Z) (Z.le (0)) xs )) (PreH8 : ((@Forall Z) (Z.ge (500)) xs )) (PreH9 : ((@Forall Z) (Z.le (0)) ys )) (PreH10 : ((@Forall Z) (Z.ge (500)) ys )),
  (GroupsArea xs ys tags len 0 0 )
.

Definition p1034_evaluate_entail_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 0)) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 retval ) ”
  &&  “ (GroupBound xs tags len g 0 retval_2 ) ”
  &&  “ (GroupBound ys tags len g 1 retval_3 ) ”
  &&  “ (GroupBound ys tags len g 0 retval_4 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= retval_2) ”
  &&  “ (retval_2 <= 500) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 501) ”
  &&  “ ((-1) <= retval_4) ”
  &&  “ (retval_4 <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ (retval_4 <= 500) ”
  &&  “ ((-1) <= retval_4) ”
  &&  “ (retval_3 <= 501) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_2 <= 500) ”
  &&  “ (0 <= retval) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 0)) -> (GroupSeparated xs ys tags len g v )) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (retval_4 <= 500)
.

Definition p1034_evaluate_entail_wit_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  ((-1) <= retval_4)
.

Definition p1034_evaluate_entail_wit_2_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (retval_3 <= 501)
.

Definition p1034_evaluate_entail_wit_2_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (0 <= retval_3)
.

Definition p1034_evaluate_entail_wit_2_split_goal_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (retval_2 <= 500)
.

Definition p1034_evaluate_entail_wit_2_split_goal_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (0 <= retval)
.

Definition p1034_evaluate_entail_wit_2_split_goal_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (v : Z), (((0 <= v) /\ (v < 0)) -> (GroupSeparated xs ys tags len g v ))
.

Definition p1034_evaluate_entail_wit_3_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h 0 retval_4 )) (PreH6 : (GroupBound ys tags len h 1 retval_3 )) (PreH7 : (GroupBound xs tags len h 0 retval_2 )) (PreH8 : (GroupBound xs tags len h 1 retval )) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : (0 <= g)) (PreH17 : (g < k)) (PreH18 : (0 <= h)) (PreH19 : (h <= g)) (PreH20 : (0 <= area)) (PreH21 : (area <= (250000 * g ))) (PreH22 : (GroupsArea xs ys tags len g area )) (PreH23 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH24 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH25 : (GroupBound xs tags len g 1 lx )) (PreH26 : (GroupBound xs tags len g 0 rx )) (PreH27 : (GroupBound ys tags len g 1 ly )) (PreH28 : (GroupBound ys tags len g 0 ty )) (PreH29 : (0 <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : (0 <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Z) (Z.le (0)) xs )) (PreH37 : ((@Forall Z) (Z.ge (500)) xs )) (PreH38 : ((@Forall Z) (Z.le (0)) ys )) (PreH39 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= (h + 1 )) ”
  &&  “ ((h + 1 ) <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h 0 retval_4 )) (PreH6 : (GroupBound ys tags len h 1 retval_3 )) (PreH7 : (GroupBound xs tags len h 0 retval_2 )) (PreH8 : (GroupBound xs tags len h 1 retval )) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : (0 <= g)) (PreH17 : (g < k)) (PreH18 : (0 <= h)) (PreH19 : (h <= g)) (PreH20 : (0 <= area)) (PreH21 : (area <= (250000 * g ))) (PreH22 : (GroupsArea xs ys tags len g area )) (PreH23 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH24 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH25 : (GroupBound xs tags len g 1 lx )) (PreH26 : (GroupBound xs tags len g 0 rx )) (PreH27 : (GroupBound ys tags len g 1 ly )) (PreH28 : (GroupBound ys tags len g 0 ty )) (PreH29 : (0 <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : (0 <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Z) (Z.le (0)) xs )) (PreH37 : ((@Forall Z) (Z.ge (500)) xs )) (PreH38 : ((@Forall Z) (Z.le (0)) ys )) (PreH39 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_3_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h 0 retval_4 )) (PreH6 : (GroupBound ys tags len h 1 retval_3 )) (PreH7 : (GroupBound xs tags len h 0 retval_2 )) (PreH8 : (GroupBound xs tags len h 1 retval )) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : (0 <= g)) (PreH17 : (g < k)) (PreH18 : (0 <= h)) (PreH19 : (h <= g)) (PreH20 : (0 <= area)) (PreH21 : (area <= (250000 * g ))) (PreH22 : (GroupsArea xs ys tags len g area )) (PreH23 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH24 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH25 : (GroupBound xs tags len g 1 lx )) (PreH26 : (GroupBound xs tags len g 0 rx )) (PreH27 : (GroupBound ys tags len g 1 ly )) (PreH28 : (GroupBound ys tags len g 0 ty )) (PreH29 : (0 <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : (0 <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Z) (Z.le (0)) xs )) (PreH37 : ((@Forall Z) (Z.ge (500)) xs )) (PreH38 : ((@Forall Z) (Z.le (0)) ys )) (PreH39 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v ))
.

Definition p1034_evaluate_entail_wit_3_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h 0 retval_4 )) (PreH4 : (GroupBound ys tags len h 1 retval_3 )) (PreH5 : (GroupBound xs tags len h 0 retval_2 )) (PreH6 : (GroupBound xs tags len h 1 retval )) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : (0 <= g)) (PreH15 : (g < k)) (PreH16 : (0 <= h)) (PreH17 : (h <= g)) (PreH18 : (0 <= area)) (PreH19 : (area <= (250000 * g ))) (PreH20 : (GroupsArea xs ys tags len g area )) (PreH21 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH23 : (GroupBound xs tags len g 1 lx )) (PreH24 : (GroupBound xs tags len g 0 rx )) (PreH25 : (GroupBound ys tags len g 1 ly )) (PreH26 : (GroupBound ys tags len g 0 ty )) (PreH27 : (0 <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : (0 <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Z) (Z.le (0)) xs )) (PreH35 : ((@Forall Z) (Z.ge (500)) xs )) (PreH36 : ((@Forall Z) (Z.le (0)) ys )) (PreH37 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= (h + 1 )) ”
  &&  “ ((h + 1 ) <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h 0 retval_4 )) (PreH4 : (GroupBound ys tags len h 1 retval_3 )) (PreH5 : (GroupBound xs tags len h 0 retval_2 )) (PreH6 : (GroupBound xs tags len h 1 retval )) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : (0 <= g)) (PreH15 : (g < k)) (PreH16 : (0 <= h)) (PreH17 : (h <= g)) (PreH18 : (0 <= area)) (PreH19 : (area <= (250000 * g ))) (PreH20 : (GroupsArea xs ys tags len g area )) (PreH21 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH23 : (GroupBound xs tags len g 1 lx )) (PreH24 : (GroupBound xs tags len g 0 rx )) (PreH25 : (GroupBound ys tags len g 1 ly )) (PreH26 : (GroupBound ys tags len g 0 ty )) (PreH27 : (0 <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : (0 <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Z) (Z.le (0)) xs )) (PreH35 : ((@Forall Z) (Z.ge (500)) xs )) (PreH36 : ((@Forall Z) (Z.le (0)) ys )) (PreH37 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_3_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h 0 retval_4 )) (PreH4 : (GroupBound ys tags len h 1 retval_3 )) (PreH5 : (GroupBound xs tags len h 0 retval_2 )) (PreH6 : (GroupBound xs tags len h 1 retval )) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : (0 <= g)) (PreH15 : (g < k)) (PreH16 : (0 <= h)) (PreH17 : (h <= g)) (PreH18 : (0 <= area)) (PreH19 : (area <= (250000 * g ))) (PreH20 : (GroupsArea xs ys tags len g area )) (PreH21 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH22 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH23 : (GroupBound xs tags len g 1 lx )) (PreH24 : (GroupBound xs tags len g 0 rx )) (PreH25 : (GroupBound ys tags len g 1 ly )) (PreH26 : (GroupBound ys tags len g 0 ty )) (PreH27 : (0 <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : (0 <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Z) (Z.le (0)) xs )) (PreH35 : ((@Forall Z) (Z.ge (500)) xs )) (PreH36 : ((@Forall Z) (Z.le (0)) ys )) (PreH37 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v ))
.

Definition p1034_evaluate_entail_wit_3_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h 0 retval_4 )) (PreH3 : (GroupBound ys tags len h 1 retval_3 )) (PreH4 : (GroupBound xs tags len h 0 retval_2 )) (PreH5 : (GroupBound xs tags len h 1 retval )) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g < k)) (PreH15 : (0 <= h)) (PreH16 : (h <= g)) (PreH17 : (0 <= area)) (PreH18 : (area <= (250000 * g ))) (PreH19 : (GroupsArea xs ys tags len g area )) (PreH20 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH22 : (GroupBound xs tags len g 1 lx )) (PreH23 : (GroupBound xs tags len g 0 rx )) (PreH24 : (GroupBound ys tags len g 1 ly )) (PreH25 : (GroupBound ys tags len g 0 ty )) (PreH26 : (0 <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : (0 <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Z) (Z.le (0)) xs )) (PreH34 : ((@Forall Z) (Z.ge (500)) xs )) (PreH35 : ((@Forall Z) (Z.le (0)) ys )) (PreH36 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= (h + 1 )) ”
  &&  “ ((h + 1 ) <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h 0 retval_4 )) (PreH3 : (GroupBound ys tags len h 1 retval_3 )) (PreH4 : (GroupBound xs tags len h 0 retval_2 )) (PreH5 : (GroupBound xs tags len h 1 retval )) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g < k)) (PreH15 : (0 <= h)) (PreH16 : (h <= g)) (PreH17 : (0 <= area)) (PreH18 : (area <= (250000 * g ))) (PreH19 : (GroupsArea xs ys tags len g area )) (PreH20 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH22 : (GroupBound xs tags len g 1 lx )) (PreH23 : (GroupBound xs tags len g 0 rx )) (PreH24 : (GroupBound ys tags len g 1 ly )) (PreH25 : (GroupBound ys tags len g 0 ty )) (PreH26 : (0 <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : (0 <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Z) (Z.le (0)) xs )) (PreH34 : ((@Forall Z) (Z.ge (500)) xs )) (PreH35 : ((@Forall Z) (Z.le (0)) ys )) (PreH36 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_3_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h 0 retval_4 )) (PreH3 : (GroupBound ys tags len h 1 retval_3 )) (PreH4 : (GroupBound xs tags len h 0 retval_2 )) (PreH5 : (GroupBound xs tags len h 1 retval )) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g < k)) (PreH15 : (0 <= h)) (PreH16 : (h <= g)) (PreH17 : (0 <= area)) (PreH18 : (area <= (250000 * g ))) (PreH19 : (GroupsArea xs ys tags len g area )) (PreH20 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH21 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH22 : (GroupBound xs tags len g 1 lx )) (PreH23 : (GroupBound xs tags len g 0 rx )) (PreH24 : (GroupBound ys tags len g 1 ly )) (PreH25 : (GroupBound ys tags len g 0 ty )) (PreH26 : (0 <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : (0 <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Z) (Z.le (0)) xs )) (PreH34 : ((@Forall Z) (Z.ge (500)) xs )) (PreH35 : ((@Forall Z) (Z.le (0)) ys )) (PreH36 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v ))
.

Definition p1034_evaluate_entail_wit_3_4 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h 0 retval_4 )) (PreH5 : (GroupBound ys tags len h 1 retval_3 )) (PreH6 : (GroupBound xs tags len h 0 retval_2 )) (PreH7 : (GroupBound xs tags len h 1 retval )) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : (0 <= g)) (PreH16 : (g < k)) (PreH17 : (0 <= h)) (PreH18 : (h <= g)) (PreH19 : (0 <= area)) (PreH20 : (area <= (250000 * g ))) (PreH21 : (GroupsArea xs ys tags len g area )) (PreH22 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH24 : (GroupBound xs tags len g 1 lx )) (PreH25 : (GroupBound xs tags len g 0 rx )) (PreH26 : (GroupBound ys tags len g 1 ly )) (PreH27 : (GroupBound ys tags len g 0 ty )) (PreH28 : (0 <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : (0 <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Z) (Z.le (0)) xs )) (PreH36 : ((@Forall Z) (Z.ge (500)) xs )) (PreH37 : ((@Forall Z) (Z.le (0)) ys )) (PreH38 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= (h + 1 )) ”
  &&  “ ((h + 1 ) <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h 0 retval_4 )) (PreH5 : (GroupBound ys tags len h 1 retval_3 )) (PreH6 : (GroupBound xs tags len h 0 retval_2 )) (PreH7 : (GroupBound xs tags len h 1 retval )) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : (0 <= g)) (PreH16 : (g < k)) (PreH17 : (0 <= h)) (PreH18 : (h <= g)) (PreH19 : (0 <= area)) (PreH20 : (area <= (250000 * g ))) (PreH21 : (GroupsArea xs ys tags len g area )) (PreH22 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH24 : (GroupBound xs tags len g 1 lx )) (PreH25 : (GroupBound xs tags len g 0 rx )) (PreH26 : (GroupBound ys tags len g 1 ly )) (PreH27 : (GroupBound ys tags len g 0 ty )) (PreH28 : (0 <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : (0 <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Z) (Z.le (0)) xs )) (PreH36 : ((@Forall Z) (Z.ge (500)) xs )) (PreH37 : ((@Forall Z) (Z.le (0)) ys )) (PreH38 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_3_4_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h 0 retval_4 )) (PreH5 : (GroupBound ys tags len h 1 retval_3 )) (PreH6 : (GroupBound xs tags len h 0 retval_2 )) (PreH7 : (GroupBound xs tags len h 1 retval )) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : (0 <= g)) (PreH16 : (g < k)) (PreH17 : (0 <= h)) (PreH18 : (h <= g)) (PreH19 : (0 <= area)) (PreH20 : (area <= (250000 * g ))) (PreH21 : (GroupsArea xs ys tags len g area )) (PreH22 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH23 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH24 : (GroupBound xs tags len g 1 lx )) (PreH25 : (GroupBound xs tags len g 0 rx )) (PreH26 : (GroupBound ys tags len g 1 ly )) (PreH27 : (GroupBound ys tags len g 0 ty )) (PreH28 : (0 <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : (0 <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Z) (Z.le (0)) xs )) (PreH36 : ((@Forall Z) (Z.ge (500)) xs )) (PreH37 : ((@Forall Z) (Z.le (0)) ys )) (PreH38 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v ))
.

Definition p1034_evaluate_entail_wit_3_5 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= (h + 1 )) ”
  &&  “ ((h + 1 ) <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v )) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_3_5_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (v : Z), (((0 <= v) /\ (v < (h + 1 ))) -> (GroupSeparated xs ys tags len g v ))
.

Definition p1034_evaluate_entail_wit_4_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= (g + 1 )) ”
  &&  “ ((g + 1 ) <= k) ”
  &&  “ (0 <= (area + ((rx - lx ) * (ty - ly ) ) )) ”
  &&  “ ((area + ((rx - lx ) * (ty - ly ) ) ) <= (250000 * (g + 1 ) )) ”
  &&  “ (GroupsArea xs ys tags len (g + 1 ) (area + ((rx - lx ) * (ty - ly ) ) ) ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < (g + 1 ))) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < (g + 1 ))) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ (GroupsArea xs ys tags len (g + 1 ) (area + ((rx - lx ) * (ty - ly ) ) ) ) ”
  &&  “ ((area + ((rx - lx ) * (ty - ly ) ) ) <= (250000 * (g + 1 ) )) ”
  &&  “ (0 <= (area + ((rx - lx ) * (ty - ly ) ) )) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_4_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < (g + 1 ))) -> (GroupSeparated xs ys tags len u v ))
.

Definition p1034_evaluate_entail_wit_4_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  (GroupsArea xs ys tags len (g + 1 ) (area + ((rx - lx ) * (ty - ly ) ) ) )
.

Definition p1034_evaluate_entail_wit_4_1_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  ((area + ((rx - lx ) * (ty - ly ) ) ) <= (250000 * (g + 1 ) ))
.

Definition p1034_evaluate_entail_wit_4_1_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  (0 <= (area + ((rx - lx ) * (ty - ly ) ) ))
.

Definition p1034_evaluate_entail_wit_4_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= (g + 1 )) ”
  &&  “ ((g + 1 ) <= k) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * (g + 1 ) )) ”
  &&  “ (GroupsArea xs ys tags len (g + 1 ) area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < (g + 1 ))) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < (g + 1 ))) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ (GroupsArea xs ys tags len (g + 1 ) area ) ”
  &&  emp
).

Definition p1034_evaluate_entail_wit_4_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < (g + 1 ))) -> (GroupSeparated xs ys tags len u v ))
.

Definition p1034_evaluate_entail_wit_4_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g 0 retval_4 )) (PreH3 : (GroupBound ys tags len g 1 retval_3 )) (PreH4 : (GroupBound xs tags len g 0 retval_2 )) (PreH5 : (GroupBound xs tags len g 1 retval )) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : (0 <= g)) (PreH14 : (g <= k)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : ((@Forall Z) (Z.le (0)) xs )) (PreH20 : ((@Forall Z) (Z.ge (500)) xs )) (PreH21 : ((@Forall Z) (Z.le (0)) ys )) (PreH22 : ((@Forall Z) (Z.ge (500)) ys )),
  (GroupsArea xs ys tags len (g + 1 ) area )
.

Definition p1034_evaluate_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z)  (PreH1 : (g >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g <= k)) (PreH10 : (0 <= area)) (PreH11 : (area <= (250000 * g ))) (PreH12 : (GroupsArea xs ys tags len g area )) (PreH13 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH14 : ((@Forall Z) (Z.le (0)) xs )) (PreH15 : ((@Forall Z) (Z.ge (500)) xs )) (PreH16 : ((@Forall Z) (Z.le (0)) ys )) (PreH17 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (AssignmentEvaluation xs ys tags len k area ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z)  (PreH1 : (g >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g <= k)) (PreH10 : (0 <= area)) (PreH11 : (area <= (250000 * g ))) (PreH12 : (GroupsArea xs ys tags len g area )) (PreH13 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH14 : ((@Forall Z) (Z.le (0)) xs )) (PreH15 : ((@Forall Z) (Z.ge (500)) xs )) (PreH16 : ((@Forall Z) (Z.le (0)) ys )) (PreH17 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ (AssignmentEvaluation xs ys tags len k area ) ”
  &&  emp
).

Definition p1034_evaluate_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z)  (PreH1 : (g >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g <= k)) (PreH10 : (0 <= area)) (PreH11 : (area <= (250000 * g ))) (PreH12 : (GroupsArea xs ys tags len g area )) (PreH13 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH14 : ((@Forall Z) (Z.le (0)) xs )) (PreH15 : ((@Forall Z) (Z.ge (500)) xs )) (PreH16 : ((@Forall Z) (Z.le (0)) ys )) (PreH17 : ((@Forall Z) (Z.ge (500)) ys )),
  (AssignmentEvaluation xs ys tags len k area )
.

Definition p1034_evaluate_return_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (AssignmentEvaluation xs ys tags len k 250001 ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ (AssignmentEvaluation xs ys tags len k 250001 ) ”
  &&  emp
).

Definition p1034_evaluate_return_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h 0 retval_4 )) (PreH7 : (GroupBound ys tags len h 1 retval_3 )) (PreH8 : (GroupBound xs tags len h 0 retval_2 )) (PreH9 : (GroupBound xs tags len h 1 retval )) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : (0 <= g)) (PreH18 : (g < k)) (PreH19 : (0 <= h)) (PreH20 : (h <= g)) (PreH21 : (0 <= area)) (PreH22 : (area <= (250000 * g ))) (PreH23 : (GroupsArea xs ys tags len g area )) (PreH24 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH25 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH26 : (GroupBound xs tags len g 1 lx )) (PreH27 : (GroupBound xs tags len g 0 rx )) (PreH28 : (GroupBound ys tags len g 1 ly )) (PreH29 : (GroupBound ys tags len g 0 ty )) (PreH30 : (0 <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : (0 <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Z) (Z.le (0)) xs )) (PreH38 : ((@Forall Z) (Z.ge (500)) xs )) (PreH39 : ((@Forall Z) (Z.le (0)) ys )) (PreH40 : ((@Forall Z) (Z.ge (500)) ys )),
  (AssignmentEvaluation xs ys tags len k 250001 )
.

Definition p1034_evaluate_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z)  (PreH1 : (g < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g <= k)) (PreH10 : (0 <= area)) (PreH11 : (area <= (250000 * g ))) (PreH12 : (GroupsArea xs ys tags len g area )) (PreH13 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH14 : ((@Forall Z) (Z.le (0)) xs )) (PreH15 : ((@Forall Z) (Z.ge (500)) xs )) (PreH16 : ((@Forall Z) (Z.le (0)) ys )) (PreH17 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= g) ”
  &&  “ (g < 4) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ (g < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g <= k) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
.

Definition p1034_evaluate_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z)  (PreH1 : (GroupBound xs tags len g 1 retval )) (PreH2 : (g < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= g)) (PreH10 : (g <= k)) (PreH11 : (0 <= area)) (PreH12 : (area <= (250000 * g ))) (PreH13 : (GroupsArea xs ys tags len g area )) (PreH14 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= g) ”
  &&  “ (g < 4) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ (GroupBound xs tags len g 1 retval ) ”
  &&  “ (g < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g <= k) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
.

Definition p1034_evaluate_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z)  (PreH1 : (GroupBound xs tags len g 0 retval_2 )) (PreH2 : (GroupBound xs tags len g 1 retval )) (PreH3 : (g < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (0 <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : (0 <= g)) (PreH11 : (g <= k)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : ((@Forall Z) (Z.le (0)) xs )) (PreH17 : ((@Forall Z) (Z.ge (500)) xs )) (PreH18 : ((@Forall Z) (Z.le (0)) ys )) (PreH19 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= g) ”
  &&  “ (g < 4) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ (GroupBound xs tags len g 0 retval_2 ) ”
  &&  “ (GroupBound xs tags len g 1 retval ) ”
  &&  “ (g < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g <= k) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
.

Definition p1034_evaluate_partial_solve_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (area: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (GroupBound ys tags len g 1 retval_3 )) (PreH2 : (GroupBound xs tags len g 0 retval_2 )) (PreH3 : (GroupBound xs tags len g 1 retval )) (PreH4 : (g < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : (0 <= g)) (PreH12 : (g <= k)) (PreH13 : (0 <= area)) (PreH14 : (area <= (250000 * g ))) (PreH15 : (GroupsArea xs ys tags len g area )) (PreH16 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= g) ”
  &&  “ (g < 4) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ (GroupBound ys tags len g 1 retval_3 ) ”
  &&  “ (GroupBound xs tags len g 0 retval_2 ) ”
  &&  “ (GroupBound xs tags len g 1 retval ) ”
  &&  “ (g < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g <= k) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
.

Definition p1034_evaluate_partial_solve_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z)  (PreH1 : (h < g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= g)) (PreH9 : (g < k)) (PreH10 : (0 <= h)) (PreH11 : (h <= g)) (PreH12 : (0 <= area)) (PreH13 : (area <= (250000 * g ))) (PreH14 : (GroupsArea xs ys tags len g area )) (PreH15 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH16 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH17 : (GroupBound xs tags len g 1 lx )) (PreH18 : (GroupBound xs tags len g 0 rx )) (PreH19 : (GroupBound ys tags len g 1 ly )) (PreH20 : (GroupBound ys tags len g 0 ty )) (PreH21 : (0 <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : (0 <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Z) (Z.le (0)) xs )) (PreH29 : ((@Forall Z) (Z.ge (500)) xs )) (PreH30 : ((@Forall Z) (Z.le (0)) ys )) (PreH31 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= h) ”
  &&  “ (h < 4) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ (h < g) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= h) ”
  &&  “ (h <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
.

Definition p1034_evaluate_partial_solve_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z)  (PreH1 : (GroupBound xs tags len h 1 retval )) (PreH2 : (h < g)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (0 <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= g)) (PreH10 : (g < k)) (PreH11 : (0 <= h)) (PreH12 : (h <= g)) (PreH13 : (0 <= area)) (PreH14 : (area <= (250000 * g ))) (PreH15 : (GroupsArea xs ys tags len g area )) (PreH16 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH17 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH18 : (GroupBound xs tags len g 1 lx )) (PreH19 : (GroupBound xs tags len g 0 rx )) (PreH20 : (GroupBound ys tags len g 1 ly )) (PreH21 : (GroupBound ys tags len g 0 ty )) (PreH22 : (0 <= lx)) (PreH23 : (lx <= rx)) (PreH24 : (rx <= 500)) (PreH25 : (0 <= ly)) (PreH26 : (ly <= 501)) (PreH27 : ((-1) <= ty)) (PreH28 : (ty <= 500)) (PreH29 : ((@Forall Z) (Z.le (0)) xs )) (PreH30 : ((@Forall Z) (Z.ge (500)) xs )) (PreH31 : ((@Forall Z) (Z.le (0)) ys )) (PreH32 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= h) ”
  &&  “ (h < 4) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ (GroupBound xs tags len h 1 retval ) ”
  &&  “ (h < g) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= h) ”
  &&  “ (h <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
.

Definition p1034_evaluate_partial_solve_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z)  (PreH1 : (GroupBound xs tags len h 0 retval_2 )) (PreH2 : (GroupBound xs tags len h 1 retval )) (PreH3 : (h < g)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (0 <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : (0 <= g)) (PreH11 : (g < k)) (PreH12 : (0 <= h)) (PreH13 : (h <= g)) (PreH14 : (0 <= area)) (PreH15 : (area <= (250000 * g ))) (PreH16 : (GroupsArea xs ys tags len g area )) (PreH17 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH18 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH19 : (GroupBound xs tags len g 1 lx )) (PreH20 : (GroupBound xs tags len g 0 rx )) (PreH21 : (GroupBound ys tags len g 1 ly )) (PreH22 : (GroupBound ys tags len g 0 ty )) (PreH23 : (0 <= lx)) (PreH24 : (lx <= rx)) (PreH25 : (rx <= 500)) (PreH26 : (0 <= ly)) (PreH27 : (ly <= 501)) (PreH28 : ((-1) <= ty)) (PreH29 : (ty <= 500)) (PreH30 : ((@Forall Z) (Z.le (0)) xs )) (PreH31 : ((@Forall Z) (Z.ge (500)) xs )) (PreH32 : ((@Forall Z) (Z.le (0)) ys )) (PreH33 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full labels n tags )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= h) ”
  &&  “ (h < 4) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ (GroupBound xs tags len h 0 retval_2 ) ”
  &&  “ (GroupBound xs tags len h 1 retval ) ”
  &&  “ (h < g) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= h) ”
  &&  “ (h <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
.

Definition p1034_evaluate_partial_solve_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (len: Z) (k: Z) (g: Z) (h: Z) (area: Z) (lx: Z) (rx: Z) (ly: Z) (ty: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (GroupBound ys tags len h 1 retval_3 )) (PreH2 : (GroupBound xs tags len h 0 retval_2 )) (PreH3 : (GroupBound xs tags len h 1 retval )) (PreH4 : (h < g)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (0 <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : (0 <= g)) (PreH12 : (g < k)) (PreH13 : (0 <= h)) (PreH14 : (h <= g)) (PreH15 : (0 <= area)) (PreH16 : (area <= (250000 * g ))) (PreH17 : (GroupsArea xs ys tags len g area )) (PreH18 : forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v ))) (PreH19 : forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v ))) (PreH20 : (GroupBound xs tags len g 1 lx )) (PreH21 : (GroupBound xs tags len g 0 rx )) (PreH22 : (GroupBound ys tags len g 1 ly )) (PreH23 : (GroupBound ys tags len g 0 ty )) (PreH24 : (0 <= lx)) (PreH25 : (lx <= rx)) (PreH26 : (rx <= 500)) (PreH27 : (0 <= ly)) (PreH28 : (ly <= 501)) (PreH29 : ((-1) <= ty)) (PreH30 : (ty <= 500)) (PreH31 : ((@Forall Z) (Z.le (0)) xs )) (PreH32 : ((@Forall Z) (Z.ge (500)) xs )) (PreH33 : ((@Forall Z) (Z.le (0)) ys )) (PreH34 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (0 <= h) ”
  &&  “ (h < 4) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ (GroupBound ys tags len h 1 retval_3 ) ”
  &&  “ (GroupBound xs tags len h 0 retval_2 ) ”
  &&  “ (GroupBound xs tags len h 1 retval ) ”
  &&  “ (h < g) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= g) ”
  &&  “ (g < k) ”
  &&  “ (0 <= h) ”
  &&  “ (h <= g) ”
  &&  “ (0 <= area) ”
  &&  “ (area <= (250000 * g )) ”
  &&  “ (GroupsArea xs ys tags len g area ) ”
  &&  “ forall (u : Z), forall (v : Z), ((((0 <= v) /\ (v < u)) /\ (u < g)) -> (GroupSeparated xs ys tags len u v )) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < h)) -> (GroupSeparated xs ys tags len g v )) ”
  &&  “ (GroupBound xs tags len g 1 lx ) ”
  &&  “ (GroupBound xs tags len g 0 rx ) ”
  &&  “ (GroupBound ys tags len g 1 ly ) ”
  &&  “ (GroupBound ys tags len g 0 ty ) ”
  &&  “ (0 <= lx) ”
  &&  “ (lx <= rx) ”
  &&  “ (rx <= 500) ”
  &&  “ (0 <= ly) ”
  &&  “ (ly <= 501) ”
  &&  “ ((-1) <= ty) ”
  &&  “ (ty <= 500) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
.

(*----- Function p1034_search -----*)

Definition p1034_search_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z)  (PreH1 : (pos <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Z) (Z.le (0)) xs )) (PreH11 : ((@Forall Z) (Z.ge (500)) xs )) (PreH12 : ((@Forall Z) (Z.le (0)) ys )) (PreH13 : ((@Forall Z) (Z.ge (500)) ys )) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH15 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  ((( &( "group" ) )) # Int  |->_)
  **  (IntArray.full labels n tags )
  **  ((( &( "saved" ) )) # Int  |-> (Znth pos tags 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1034_search_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z)  (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos < n)) (PreH8 : (0 <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH11 : (0 <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH20 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  ((( &( "lower" ) )) # Int  |->_)
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition p1034_search_safety_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z)  (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos < n)) (PreH8 : (0 <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH11 : (0 <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH20 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  ((( &( "lower" ) )) # Int  |->_)
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_search_safety_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition p1034_search_safety_wit_5 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_search_safety_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n ((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
|--
  “ ((group + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (group + 1 )) ”
.

Definition p1034_search_safety_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n ((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> retval_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_search_safety_wit_8 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n ((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ ((group + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (group + 1 )) ”
.

Definition p1034_search_safety_wit_9 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n ((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1034_search_entail_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z)  (PreH1 : (pos <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Z) (Z.le (0)) xs )) (PreH11 : ((@Forall Z) (Z.ge (500)) xs )) (PreH12 : ((@Forall Z) (Z.le (0)) ys )) (PreH13 : ((@Forall Z) (Z.ge (500)) ys )) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH15 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n tags )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ ((Znth pos tags 0) = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k 0 best best ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z)  (PreH1 : (pos <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Z) (Z.le (0)) xs )) (PreH11 : ((@Forall Z) (Z.ge (500)) xs )) (PreH12 : ((@Forall Z) (Z.le (0)) ys )) (PreH13 : ((@Forall Z) (Z.ge (500)) ys )) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH15 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k 0 best best ) ”
  &&  emp
).

Definition p1034_search_entail_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z)  (PreH1 : (pos <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Z) (Z.le (0)) xs )) (PreH11 : ((@Forall Z) (Z.ge (500)) xs )) (PreH12 : ((@Forall Z) (Z.le (0)) ys )) (PreH13 : ((@Forall Z) (Z.ge (500)) ys )) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH15 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (AssignmentMinimum xs ys tags pos k 0 best best )
.

Definition p1034_search_entail_wit_2_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n ((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= (group + 1 )) ”
  &&  “ ((group + 1 ) <= k) ”
  &&  “ (saved = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k (group + 1 ) best retval_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k (group + 1 ) best retval_2 ) ”
  &&  “ (retval_2 <= best) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) = tags) ”
  &&  emp
).

Definition p1034_search_entail_wit_2_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (AssignmentMinimum xs ys tags pos k (group + 1 ) best retval_2 )
.

Definition p1034_search_entail_wit_2_1_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (retval_2 <= best)
.

Definition p1034_search_entail_wit_2_1_split_goal_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (0 <= retval_2)
.

Definition p1034_search_entail_wit_2_1_split_goal_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) = tags)
.

Definition p1034_search_entail_wit_2_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n ((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= (group + 1 )) ”
  &&  “ ((group + 1 ) <= k) ”
  &&  “ (saved = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k (group + 1 ) best best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k (group + 1 ) best best_2 ) ”
  &&  “ (((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) = tags) ”
  &&  emp
).

Definition p1034_search_entail_wit_2_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (AssignmentMinimum xs ys tags pos k (group + 1 ) best best_2 )
.

Definition p1034_search_entail_wit_2_2_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (((@replace_Znth Z) (pos) (saved) (((@replace_Znth Z) (pos) (group) (tags)))) = tags)
.

Definition p1034_search_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z)  (PreH1 : (group >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos < n)) (PreH8 : (0 <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH11 : (0 <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH20 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (AssignmentMinimum xs ys tags pos k k best best_2 ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z)  (PreH1 : (group >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos < n)) (PreH8 : (0 <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH11 : (0 <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH20 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k k best best_2 ) ”
  &&  emp
).

Definition p1034_search_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z)  (PreH1 : (group >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos < n)) (PreH8 : (0 <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH11 : (0 <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH20 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (AssignmentMinimum xs ys tags pos k k best best_2 )
.

Definition p1034_search_return_wit_2 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval )) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos <= n)) (PreH10 : (0 <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Z) (Z.le (0)) xs )) (PreH13 : ((@Forall Z) (Z.ge (500)) xs )) (PreH14 : ((@Forall Z) (Z.le (0)) ys )) (PreH15 : ((@Forall Z) (Z.ge (500)) ys )) (PreH16 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH17 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (AssignmentMinimum xs ys tags pos k k best best ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval )) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos <= n)) (PreH10 : (0 <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Z) (Z.le (0)) xs )) (PreH13 : ((@Forall Z) (Z.ge (500)) xs )) (PreH14 : ((@Forall Z) (Z.le (0)) ys )) (PreH15 : ((@Forall Z) (Z.ge (500)) ys )) (PreH16 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH17 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags n k k best best ) ”
  &&  emp
).

Definition p1034_search_return_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval )) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos <= n)) (PreH10 : (0 <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Z) (Z.le (0)) xs )) (PreH13 : ((@Forall Z) (Z.ge (500)) xs )) (PreH14 : ((@Forall Z) (Z.le (0)) ys )) (PreH15 : ((@Forall Z) (Z.ge (500)) ys )) (PreH16 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH17 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (AssignmentMinimum xs ys tags n k k best best )
.

Definition p1034_search_return_wit_3 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval )) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos <= n)) (PreH10 : (0 <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Z) (Z.le (0)) xs )) (PreH13 : ((@Forall Z) (Z.ge (500)) xs )) (PreH14 : ((@Forall Z) (Z.le (0)) ys )) (PreH15 : ((@Forall Z) (Z.ge (500)) ys )) (PreH16 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH17 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (AssignmentMinimum xs ys tags pos k k best retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval )) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos <= n)) (PreH10 : (0 <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Z) (Z.le (0)) xs )) (PreH13 : ((@Forall Z) (Z.ge (500)) xs )) (PreH14 : ((@Forall Z) (Z.le (0)) ys )) (PreH15 : ((@Forall Z) (Z.ge (500)) ys )) (PreH16 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH17 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags n k k best retval ) ”
  &&  emp
).

Definition p1034_search_return_wit_3_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (pos: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval )) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos <= n)) (PreH10 : (0 <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Z) (Z.le (0)) xs )) (PreH13 : ((@Forall Z) (Z.ge (500)) xs )) (PreH14 : ((@Forall Z) (Z.le (0)) ys )) (PreH15 : ((@Forall Z) (Z.ge (500)) ys )) (PreH16 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH17 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (AssignmentMinimum xs ys tags n k k best retval )
.

Definition p1034_search_partial_solve_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z)  (PreH1 : (pos = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Z) (Z.le (0)) xs )) (PreH11 : ((@Forall Z) (Z.ge (500)) xs )) (PreH12 : ((@Forall Z) (Z.le (0)) ys )) (PreH13 : ((@Forall Z) (Z.ge (500)) ys )) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH15 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ (pos = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
.

Definition p1034_search_partial_solve_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z)  (PreH1 : (pos <> n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Z) (Z.le (0)) xs )) (PreH11 : ((@Forall Z) (Z.ge (500)) xs )) (PreH12 : ((@Forall Z) (Z.le (0)) ys )) (PreH13 : ((@Forall Z) (Z.ge (500)) ys )) (PreH14 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH15 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (pos <> n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int  |-> (Znth pos tags 0))
  **  (IntArray.missing_i labels pos 0 n tags )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition p1034_search_partial_solve_wit_3 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z)  (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos < n)) (PreH8 : (0 <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH11 : (0 <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH20 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (group < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= group) ”
  &&  “ (group <= k) ”
  &&  “ (saved = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k group best best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i labels pos 0 n tags )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition p1034_search_partial_solve_wit_4 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z)  (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : (0 <= pos)) (PreH7 : (pos < n)) (PreH8 : (0 <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH11 : (0 <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH15 : ((@Forall Z) (Z.le (0)) xs )) (PreH16 : ((@Forall Z) (Z.ge (500)) xs )) (PreH17 : ((@Forall Z) (Z.le (0)) ys )) (PreH18 : ((@Forall Z) (Z.ge (500)) ys )) (PreH19 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH20 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= (pos + 1 )) ”
  &&  “ ((pos + 1 ) <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ (group < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= group) ”
  &&  “ (group <= k) ”
  &&  “ (saved = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k group best best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
.

Definition p1034_search_partial_solve_wit_5_pure :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (best_2 <= INT_MAX)) (PreH2 : (saved <= INT_MAX)) (PreH3 : (group <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (best_2 >= INT_MIN)) (PreH9 : (saved >= INT_MIN)) (PreH10 : (group >= INT_MIN)) (PreH11 : (pos >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (retval < best_2)) (PreH16 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH17 : (group < k)) (PreH18 : (1 <= n)) (PreH19 : (n <= 50)) (PreH20 : (1 <= k)) (PreH21 : (k <= 4)) (PreH22 : (0 <= pos)) (PreH23 : (pos < n)) (PreH24 : (0 <= group)) (PreH25 : (group <= k)) (PreH26 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH27 : (0 <= best_2)) (PreH28 : (best_2 <= best)) (PreH29 : (best <= 250001)) (PreH30 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH31 : ((@Forall Z) (Z.le (0)) xs )) (PreH32 : ((@Forall Z) (Z.ge (500)) xs )) (PreH33 : ((@Forall Z) (Z.le (0)) ys )) (PreH34 : ((@Forall Z) (Z.ge (500)) ys )) (PreH35 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH36 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
).

Definition p1034_search_partial_solve_wit_5_pure_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (best_2 <= INT_MAX)) (PreH2 : (saved <= INT_MAX)) (PreH3 : (group <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (best_2 >= INT_MIN)) (PreH9 : (saved >= INT_MIN)) (PreH10 : (group >= INT_MIN)) (PreH11 : (pos >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (retval < best_2)) (PreH16 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH17 : (group < k)) (PreH18 : (1 <= n)) (PreH19 : (n <= 50)) (PreH20 : (1 <= k)) (PreH21 : (k <= 4)) (PreH22 : (0 <= pos)) (PreH23 : (pos < n)) (PreH24 : (0 <= group)) (PreH25 : (group <= k)) (PreH26 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH27 : (0 <= best_2)) (PreH28 : (best_2 <= best)) (PreH29 : (best <= 250001)) (PreH30 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH31 : ((@Forall Z) (Z.le (0)) xs )) (PreH32 : ((@Forall Z) (Z.ge (500)) xs )) (PreH33 : ((@Forall Z) (Z.le (0)) ys )) (PreH34 : ((@Forall Z) (Z.ge (500)) ys )) (PreH35 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH36 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
.

Definition p1034_search_partial_solve_wit_5_pure_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (best_2 <= INT_MAX)) (PreH2 : (saved <= INT_MAX)) (PreH3 : (group <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (best_2 >= INT_MIN)) (PreH9 : (saved >= INT_MIN)) (PreH10 : (group >= INT_MIN)) (PreH11 : (pos >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (retval < best_2)) (PreH16 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH17 : (group < k)) (PreH18 : (1 <= n)) (PreH19 : (n <= 50)) (PreH20 : (1 <= k)) (PreH21 : (k <= 4)) (PreH22 : (0 <= pos)) (PreH23 : (pos < n)) (PreH24 : (0 <= group)) (PreH25 : (group <= k)) (PreH26 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH27 : (0 <= best_2)) (PreH28 : (best_2 <= best)) (PreH29 : (best <= 250001)) (PreH30 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH31 : ((@Forall Z) (Z.le (0)) xs )) (PreH32 : ((@Forall Z) (Z.ge (500)) xs )) (PreH33 : ((@Forall Z) (Z.le (0)) ys )) (PreH34 : ((@Forall Z) (Z.ge (500)) ys )) (PreH35 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH36 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  ((( &( "lower" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "group" ) )) # Int  |-> group)
  **  ((( &( "saved" ) )) # Int  |-> saved)
  **  ((( &( "best" ) )) # Int  |-> best_2)
|--
  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
.

Definition p1034_search_partial_solve_wit_5_aux :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= (pos + 1 )) ”
  &&  “ ((pos + 1 ) <= n) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= 250001) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) ((pos + 1 )) (((@replace_Znth Z) (pos) (group) (tags)))) ) ”
  &&  “ (retval < best_2) ”
  &&  “ (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval ) ”
  &&  “ (group < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= group) ”
  &&  “ (group <= k) ”
  &&  “ (saved = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k group best best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
.

Definition p1034_search_partial_solve_wit_5 := p1034_search_partial_solve_wit_5_pure -> p1034_search_partial_solve_wit_5_aux.

Definition p1034_search_partial_solve_wit_6 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 )) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : (0 <= pos)) (PreH10 : (pos < n)) (PreH11 : (0 <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH14 : (0 <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH18 : ((@Forall Z) (Z.le (0)) xs )) (PreH19 : ((@Forall Z) (Z.ge (500)) xs )) (PreH20 : ((@Forall Z) (Z.le (0)) ys )) (PreH21 : ((@Forall Z) (Z.ge (500)) ys )) (PreH22 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH23 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
|--
  “ (AssignmentMinimum xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k k best_2 retval_2 ) ”
  &&  “ (retval < best_2) ”
  &&  “ (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval ) ”
  &&  “ (group < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= group) ”
  &&  “ (group <= k) ”
  &&  “ (saved = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k group best best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i labels pos 0 n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

Definition p1034_search_partial_solve_wit_7 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (pos: Z) (best: Z) (group: Z) (saved: Z) (best_2: Z) (retval: Z)  (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval )) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : (0 <= pos)) (PreH9 : (pos < n)) (PreH10 : (0 <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Z) (pos) (tags) (0)))) (PreH13 : (0 <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2 )) (PreH17 : ((@Forall Z) (Z.le (0)) xs )) (PreH18 : ((@Forall Z) (Z.ge (500)) xs )) (PreH19 : ((@Forall Z) (Z.le (0)) ys )) (PreH20 : ((@Forall Z) (Z.ge (500)) ys )) (PreH21 : ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) )) (PreH22 : ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n ((@replace_Znth Z) (pos) (group) (tags)) )
|--
  “ (retval >= best_2) ”
  &&  “ (AssignmentEvaluation xs ys ((@replace_Znth Z) (pos) (group) (tags)) (pos + 1 ) k retval ) ”
  &&  “ (group < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < n) ”
  &&  “ (0 <= group) ”
  &&  “ (group <= k) ”
  &&  “ (saved = ((@Znth Z) (pos) (tags) (0))) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= best) ”
  &&  “ (best <= 250001) ”
  &&  “ (AssignmentMinimum xs ys tags pos k group best best_2 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (pos) (tags)) ) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i labels pos 0 n ((@replace_Znth Z) (pos) (group) (tags)) )
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
.

(*----- Function P1034 -----*)

Definition P1034_safety_wit_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Z) (Z.le (0)) xs )) (PreH6 : ((@Forall Z) (Z.ge (500)) xs )) (PreH7 : ((@Forall Z) (Z.le (0)) ys )) (PreH8 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1034_safety_wit_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Z) (Z.le (0)) xs )) (PreH6 : ((@Forall Z) (Z.ge (500)) xs )) (PreH7 : ((@Forall Z) (Z.le (0)) ys )) (PreH8 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (250001 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 250001) ”
.

Definition P1034_return_wit_1 :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (AssignmentMinimum xs ys tags 0 k k 250001 retval )) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((@Forall Z) (Z.le (0)) xs )) (PreH7 : ((@Forall Z) (Z.ge (500)) xs )) (PreH8 : ((@Forall Z) (Z.le (0)) ys )) (PreH9 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (MinimumRectangleCoverArea xs ys k retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (retval: Z)  (PreH1 : (AssignmentMinimum xs ys tags 0 k k 250001 retval )) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((@Forall Z) (Z.le (0)) xs )) (PreH7 : ((@Forall Z) (Z.ge (500)) xs )) (PreH8 : ((@Forall Z) (Z.le (0)) ys )) (PreH9 : ((@Forall Z) (Z.ge (500)) ys )),
  TT && emp 
|--
  “ (MinimumRectangleCoverArea xs ys k retval ) ”
  &&  emp
).

Definition P1034_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (n: Z) (k: Z) (retval: Z)  (PreH1 : (AssignmentMinimum xs ys tags 0 k k 250001 retval )) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((@Forall Z) (Z.le (0)) xs )) (PreH7 : ((@Forall Z) (Z.ge (500)) xs )) (PreH8 : ((@Forall Z) (Z.le (0)) ys )) (PreH9 : ((@Forall Z) (Z.ge (500)) ys )),
  (MinimumRectangleCoverArea xs ys k retval )
.

Definition P1034_partial_solve_wit_1_pure :=
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Z) (Z.le (0)) xs )) (PreH6 : ((@Forall Z) (Z.ge (500)) xs )) (PreH7 : ((@Forall Z) (Z.le (0)) ys )) (PreH8 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (0) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (tags)) ) ”
) \/
(
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((@Forall Z) (Z.le (0)) xs )) (PreH10 : ((@Forall Z) (Z.ge (500)) xs )) (PreH11 : ((@Forall Z) (Z.le (0)) ys )) (PreH12 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (0) (tags)) ) ”
).

Definition P1034_partial_solve_wit_1_pure_split_goal_1 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((@Forall Z) (Z.le (0)) xs )) (PreH10 : ((@Forall Z) (Z.ge (500)) xs )) (PreH11 : ((@Forall Z) (Z.le (0)) ys )) (PreH12 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (tags)) ) ”
.

Definition P1034_partial_solve_wit_1_pure_split_goal_2 :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((@Forall Z) (Z.le (0)) xs )) (PreH10 : ((@Forall Z) (Z.ge (500)) xs )) (PreH11 : ((@Forall Z) (Z.le (0)) ys )) (PreH12 : ((@Forall Z) (Z.ge (500)) ys )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "labels" ) )) # Ptr  |-> labels)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (0) (tags)) ) ”
.

Definition P1034_partial_solve_wit_1_aux :=
forall (xs: (@list Z)) (ys: (@list Z)) (tags: (@list Z)) (x: Z) (y: Z) (labels: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Z) (Z.le (0)) xs )) (PreH6 : ((@Forall Z) (Z.ge (500)) xs )) (PreH7 : ((@Forall Z) (Z.le (0)) ys )) (PreH8 : ((@Forall Z) (Z.ge (500)) ys )),
  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 250001) ”
  &&  “ (250001 <= 250001) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ((@sublist Z) (0) (0) (tags)) ) ”
  &&  “ ((@Forall Z) (Z.gt (k)) ((@sublist Z) (0) (0) (tags)) ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ ((@Forall Z) (Z.le (0)) xs ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) xs ) ”
  &&  “ ((@Forall Z) (Z.le (0)) ys ) ”
  &&  “ ((@Forall Z) (Z.ge (500)) ys ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )
  **  (IntArray.full labels n tags )
.

Definition P1034_partial_solve_wit_1 := P1034_partial_solve_wit_1_pure -> P1034_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_p1034_bound_safety_wit_1 : p1034_bound_safety_wit_1.
Axiom proof_of_p1034_bound_safety_wit_2 : p1034_bound_safety_wit_2.
Axiom proof_of_p1034_bound_safety_wit_3 : p1034_bound_safety_wit_3.
Axiom proof_of_p1034_bound_safety_wit_4 : p1034_bound_safety_wit_4.
Axiom proof_of_p1034_bound_safety_wit_5 : p1034_bound_safety_wit_5.
Axiom proof_of_p1034_bound_safety_wit_6 : p1034_bound_safety_wit_6.
Axiom proof_of_p1034_bound_safety_wit_7 : p1034_bound_safety_wit_7.
Axiom proof_of_p1034_bound_safety_wit_8 : p1034_bound_safety_wit_8.
Axiom proof_of_p1034_bound_safety_wit_9 : p1034_bound_safety_wit_9.
Axiom proof_of_p1034_bound_safety_wit_10 : p1034_bound_safety_wit_10.
Axiom proof_of_p1034_bound_safety_wit_11 : p1034_bound_safety_wit_11.
Axiom proof_of_p1034_bound_safety_wit_12 : p1034_bound_safety_wit_12.
Axiom proof_of_p1034_bound_safety_wit_13 : p1034_bound_safety_wit_13.
Axiom proof_of_p1034_bound_safety_wit_14 : p1034_bound_safety_wit_14.
Axiom proof_of_p1034_bound_safety_wit_15 : p1034_bound_safety_wit_15.
Axiom proof_of_p1034_bound_safety_wit_16 : p1034_bound_safety_wit_16.
Axiom proof_of_p1034_bound_safety_wit_17 : p1034_bound_safety_wit_17.
Axiom proof_of_p1034_bound_entail_wit_1_1 : p1034_bound_entail_wit_1_1.
Axiom proof_of_p1034_bound_entail_wit_1_2 : p1034_bound_entail_wit_1_2.
Axiom proof_of_p1034_bound_entail_wit_2_1 : p1034_bound_entail_wit_2_1.
Axiom proof_of_p1034_bound_entail_wit_2_2 : p1034_bound_entail_wit_2_2.
Axiom proof_of_p1034_bound_entail_wit_2_3 : p1034_bound_entail_wit_2_3.
Axiom proof_of_p1034_bound_entail_wit_2_4 : p1034_bound_entail_wit_2_4.
Axiom proof_of_p1034_bound_entail_wit_2_5 : p1034_bound_entail_wit_2_5.
Axiom proof_of_p1034_bound_return_wit_1 : p1034_bound_return_wit_1.
Axiom proof_of_p1034_bound_partial_solve_wit_1 : p1034_bound_partial_solve_wit_1.
Axiom proof_of_p1034_bound_partial_solve_wit_2 : p1034_bound_partial_solve_wit_2.
Axiom proof_of_p1034_evaluate_safety_wit_1 : p1034_evaluate_safety_wit_1.
Axiom proof_of_p1034_evaluate_safety_wit_2 : p1034_evaluate_safety_wit_2.
Axiom proof_of_p1034_evaluate_safety_wit_3 : p1034_evaluate_safety_wit_3.
Axiom proof_of_p1034_evaluate_safety_wit_4 : p1034_evaluate_safety_wit_4.
Axiom proof_of_p1034_evaluate_safety_wit_5 : p1034_evaluate_safety_wit_5.
Axiom proof_of_p1034_evaluate_safety_wit_6 : p1034_evaluate_safety_wit_6.
Axiom proof_of_p1034_evaluate_safety_wit_7 : p1034_evaluate_safety_wit_7.
Axiom proof_of_p1034_evaluate_safety_wit_8 : p1034_evaluate_safety_wit_8.
Axiom proof_of_p1034_evaluate_safety_wit_9 : p1034_evaluate_safety_wit_9.
Axiom proof_of_p1034_evaluate_safety_wit_10 : p1034_evaluate_safety_wit_10.
Axiom proof_of_p1034_evaluate_safety_wit_11 : p1034_evaluate_safety_wit_11.
Axiom proof_of_p1034_evaluate_safety_wit_12 : p1034_evaluate_safety_wit_12.
Axiom proof_of_p1034_evaluate_safety_wit_13 : p1034_evaluate_safety_wit_13.
Axiom proof_of_p1034_evaluate_safety_wit_14 : p1034_evaluate_safety_wit_14.
Axiom proof_of_p1034_evaluate_safety_wit_15 : p1034_evaluate_safety_wit_15.
Axiom proof_of_p1034_evaluate_safety_wit_16 : p1034_evaluate_safety_wit_16.
Axiom proof_of_p1034_evaluate_safety_wit_17 : p1034_evaluate_safety_wit_17.
Axiom proof_of_p1034_evaluate_safety_wit_18 : p1034_evaluate_safety_wit_18.
Axiom proof_of_p1034_evaluate_safety_wit_19 : p1034_evaluate_safety_wit_19.
Axiom proof_of_p1034_evaluate_safety_wit_20 : p1034_evaluate_safety_wit_20.
Axiom proof_of_p1034_evaluate_safety_wit_21 : p1034_evaluate_safety_wit_21.
Axiom proof_of_p1034_evaluate_safety_wit_22 : p1034_evaluate_safety_wit_22.
Axiom proof_of_p1034_evaluate_safety_wit_23 : p1034_evaluate_safety_wit_23.
Axiom proof_of_p1034_evaluate_safety_wit_24 : p1034_evaluate_safety_wit_24.
Axiom proof_of_p1034_evaluate_safety_wit_25 : p1034_evaluate_safety_wit_25.
Axiom proof_of_p1034_evaluate_safety_wit_26 : p1034_evaluate_safety_wit_26.
Axiom proof_of_p1034_evaluate_safety_wit_27 : p1034_evaluate_safety_wit_27.
Axiom proof_of_p1034_evaluate_safety_wit_28 : p1034_evaluate_safety_wit_28.
Axiom proof_of_p1034_evaluate_safety_wit_29 : p1034_evaluate_safety_wit_29.
Axiom proof_of_p1034_evaluate_safety_wit_30 : p1034_evaluate_safety_wit_30.
Axiom proof_of_p1034_evaluate_entail_wit_1 : p1034_evaluate_entail_wit_1.
Axiom proof_of_p1034_evaluate_entail_wit_2 : p1034_evaluate_entail_wit_2.
Axiom proof_of_p1034_evaluate_entail_wit_3_1 : p1034_evaluate_entail_wit_3_1.
Axiom proof_of_p1034_evaluate_entail_wit_3_2 : p1034_evaluate_entail_wit_3_2.
Axiom proof_of_p1034_evaluate_entail_wit_3_3 : p1034_evaluate_entail_wit_3_3.
Axiom proof_of_p1034_evaluate_entail_wit_3_4 : p1034_evaluate_entail_wit_3_4.
Axiom proof_of_p1034_evaluate_entail_wit_3_5 : p1034_evaluate_entail_wit_3_5.
Axiom proof_of_p1034_evaluate_entail_wit_4_1 : p1034_evaluate_entail_wit_4_1.
Axiom proof_of_p1034_evaluate_entail_wit_4_2 : p1034_evaluate_entail_wit_4_2.
Axiom proof_of_p1034_evaluate_return_wit_1 : p1034_evaluate_return_wit_1.
Axiom proof_of_p1034_evaluate_return_wit_2 : p1034_evaluate_return_wit_2.
Axiom proof_of_p1034_evaluate_partial_solve_wit_1 : p1034_evaluate_partial_solve_wit_1.
Axiom proof_of_p1034_evaluate_partial_solve_wit_2 : p1034_evaluate_partial_solve_wit_2.
Axiom proof_of_p1034_evaluate_partial_solve_wit_3 : p1034_evaluate_partial_solve_wit_3.
Axiom proof_of_p1034_evaluate_partial_solve_wit_4 : p1034_evaluate_partial_solve_wit_4.
Axiom proof_of_p1034_evaluate_partial_solve_wit_5 : p1034_evaluate_partial_solve_wit_5.
Axiom proof_of_p1034_evaluate_partial_solve_wit_6 : p1034_evaluate_partial_solve_wit_6.
Axiom proof_of_p1034_evaluate_partial_solve_wit_7 : p1034_evaluate_partial_solve_wit_7.
Axiom proof_of_p1034_evaluate_partial_solve_wit_8 : p1034_evaluate_partial_solve_wit_8.
Axiom proof_of_p1034_search_safety_wit_1 : p1034_search_safety_wit_1.
Axiom proof_of_p1034_search_safety_wit_2 : p1034_search_safety_wit_2.
Axiom proof_of_p1034_search_safety_wit_3 : p1034_search_safety_wit_3.
Axiom proof_of_p1034_search_safety_wit_4 : p1034_search_safety_wit_4.
Axiom proof_of_p1034_search_safety_wit_5 : p1034_search_safety_wit_5.
Axiom proof_of_p1034_search_safety_wit_6 : p1034_search_safety_wit_6.
Axiom proof_of_p1034_search_safety_wit_7 : p1034_search_safety_wit_7.
Axiom proof_of_p1034_search_safety_wit_8 : p1034_search_safety_wit_8.
Axiom proof_of_p1034_search_safety_wit_9 : p1034_search_safety_wit_9.
Axiom proof_of_p1034_search_entail_wit_1 : p1034_search_entail_wit_1.
Axiom proof_of_p1034_search_entail_wit_2_1 : p1034_search_entail_wit_2_1.
Axiom proof_of_p1034_search_entail_wit_2_2 : p1034_search_entail_wit_2_2.
Axiom proof_of_p1034_search_return_wit_1 : p1034_search_return_wit_1.
Axiom proof_of_p1034_search_return_wit_2 : p1034_search_return_wit_2.
Axiom proof_of_p1034_search_return_wit_3 : p1034_search_return_wit_3.
Axiom proof_of_p1034_search_partial_solve_wit_1 : p1034_search_partial_solve_wit_1.
Axiom proof_of_p1034_search_partial_solve_wit_2 : p1034_search_partial_solve_wit_2.
Axiom proof_of_p1034_search_partial_solve_wit_3 : p1034_search_partial_solve_wit_3.
Axiom proof_of_p1034_search_partial_solve_wit_4 : p1034_search_partial_solve_wit_4.
Axiom proof_of_p1034_search_partial_solve_wit_5_pure : p1034_search_partial_solve_wit_5_pure.
Axiom proof_of_p1034_search_partial_solve_wit_5 : p1034_search_partial_solve_wit_5.
Axiom proof_of_p1034_search_partial_solve_wit_6 : p1034_search_partial_solve_wit_6.
Axiom proof_of_p1034_search_partial_solve_wit_7 : p1034_search_partial_solve_wit_7.
Axiom proof_of_P1034_safety_wit_1 : P1034_safety_wit_1.
Axiom proof_of_P1034_safety_wit_2 : P1034_safety_wit_2.
Axiom proof_of_P1034_return_wit_1 : P1034_return_wit_1.
Axiom proof_of_P1034_partial_solve_wit_1_pure : P1034_partial_solve_wit_1_pure.
Axiom proof_of_P1034_partial_solve_wit_1 : P1034_partial_solve_wit_1.

End VC_Correct.
