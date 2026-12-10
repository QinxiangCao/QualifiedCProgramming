From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64;  * i64;  * i64;  * i64; i32;  * i64], void)%ctype :=
  fun F =>
ALL (_ : Inhabited ((Z * Z) * Z)),
ALL (queries: (@list ((Z * Z) * Z))),
ALL (left_limits: (@list Z)),
ALL (times: (@list Z)),
ALL (maxima: (@list Z)),
HoareFun ([i64; i64;  * i64;  * i64;  * i64; i32;  * i64], void)%ctype
  (fun '((_ as A), ((_ as B), ((_ as ql), ((_ as qt), ((_ as qm), ((_ as n), (_ as out))))))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000))) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant)))))) ”
  &&  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full_shape out n )))
  (fun '((_ as A), ((_ as B), ((_ as ql), ((_ as qt), ((_ as qm), ((_ as n), (_ as out))))))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec A B queries result ) ”
  &&  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full out n result )))
  F.
End solver.
Module answer_query.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), ((_ as l), ((_ as t), (_ as m))))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), ((_ as l), ((_ as t), (_ as m))))) retval =>
  (“ ((-1) <= retval) ”
  &&  “ (retval <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) retval ) ”
  &&  emp))
  F.
End answer_query.
Module range_sum.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), ((_ as l), (_ as r)))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= 2000000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), ((_ as l), (_ as r)))) retval =>
  (“ (retval = (((((A + ((l - 1 ) * B ) ) + A ) + ((r - 1 ) * B ) ) * ((r - l ) + 1 ) ) ÷ 2 )) ”
  &&  emp))
  F.
End range_sum.
Module height.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), (_ as i))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), (_ as i))) retval =>
  (“ (retval = (A + ((i - 1 ) * B ) )) ”
  &&  emp))
  F.
End height.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module answer_query.
Definition default : Assertion :=
  func_ptr_spec ( &( "answer_query" ) ) Specs.answer_query.default.
End answer_query.
Module range_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "range_sum" ) ) Specs.range_sum.default.
End range_sum.
Module height.
Definition default : Assertion :=
  func_ptr_spec ( &( "height" ) ) Specs.height.default.
End height.
End FnPtrSpec.

(*----- Function height -----*)

Definition height_safety_wit_1 :=
forall (A: Z) (B: Z) (i: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((A + ((i - 1 ) * B ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (A + ((i - 1 ) * B ) )) ”
.

Definition height_safety_wit_2 :=
forall (A: Z) (B: Z) (i: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ (((i - 1 ) * B ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((i - 1 ) * B )) ”
.

Definition height_safety_wit_3 :=
forall (A: Z) (B: Z) (i: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((i - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (i - 1 )) ”
.

Definition height_safety_wit_4 :=
forall (A: Z) (B: Z) (i: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition height_return_wit_1 :=
forall (A: Z) (B: Z) (i: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000000)),
  TT && emp 
|--
  “ ((A + ((i - 1 ) * B ) ) = (A + ((i - 1 ) * B ) )) ”
  &&  emp
.

(*----- Function range_sum -----*)

Definition range_sum_safety_wit_1 :=
forall (A: Z) (B: Z) (l: Z) (r: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)),
  ((( &( "cnt" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ (((r - l ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((r - l ) + 1 )) ”
.

Definition range_sum_safety_wit_2 :=
forall (A: Z) (B: Z) (l: Z) (r: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)),
  ((( &( "cnt" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ ((r - l ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (r - l )) ”
.

Definition range_sum_safety_wit_3 :=
forall (A: Z) (B: Z) (l: Z) (r: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)),
  ((( &( "cnt" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition range_sum_safety_wit_4 :=
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (A + ((r - 1 ) * B ) ))) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)),
  ((( &( "cnt" ) )) # Int64  |-> ((r - l ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ ((((retval + retval_2 ) * ((r - l ) + 1 ) ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition range_sum_safety_wit_5 :=
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (A + ((r - 1 ) * B ) ))) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)),
  ((( &( "cnt" ) )) # Int64  |-> ((r - l ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ (((retval + retval_2 ) * ((r - l ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((retval + retval_2 ) * ((r - l ) + 1 ) )) ”
.

Definition range_sum_safety_wit_6 :=
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (A + ((r - 1 ) * B ) ))) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)),
  ((( &( "cnt" ) )) # Int64  |-> ((r - l ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ ((retval + retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (retval + retval_2 )) ”
.

Definition range_sum_safety_wit_7 :=
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (A + ((r - 1 ) * B ) ))) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)),
  ((( &( "cnt" ) )) # Int64  |-> ((r - l ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition range_sum_return_wit_1 :=
(
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (A + ((r - 1 ) * B ) ))) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)),
  TT && emp 
|--
  “ ((((retval + retval_2 ) * ((r - l ) + 1 ) ) ÷ 2 ) = (((((A + ((l - 1 ) * B ) ) + A ) + ((r - 1 ) * B ) ) * ((r - l ) + 1 ) ) ÷ 2 )) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (A + ((r - 1 ) * B ) ))) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)),
  TT && emp 
|--
  “ (((((A + ((l - 1 ) * B ) ) + (A + ((r - 1 ) * B ) ) ) * ((r - l ) + 1 ) ) ÷ 2 ) = (((((A + ((l - 1 ) * B ) ) + A ) + ((r - 1 ) * B ) ) * ((r - l ) + 1 ) ) ÷ 2 )) ”
  &&  emp
).

Definition range_sum_return_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (A + ((r - 1 ) * B ) ))) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)),
  (((((A + ((l - 1 ) * B ) ) + (A + ((r - 1 ) * B ) ) ) * ((r - l ) + 1 ) ) ÷ 2 ) = (((((A + ((l - 1 ) * B ) ) + A ) + ((r - 1 ) * B ) ) * ((r - l ) + 1 ) ) ÷ 2 ))
.

Definition range_sum_partial_solve_wit_1 :=
forall (A: Z) (B: Z) (l: Z) (r: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= 2000000)),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 2000000) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= 2000000) ”
  &&  emp
.

Definition range_sum_partial_solve_wit_2 :=
forall (A: Z) (B: Z) (l: Z) (r: Z) (retval: Z)  (PreH1 : (retval = (A + ((l - 1 ) * B ) ))) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= r)) (PreH8 : (r <= 2000000)),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= 2000000) ”
  &&  “ (retval = (A + ((l - 1 ) * B ) )) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= 2000000) ”
  &&  emp
.

(*----- Function answer_query -----*)

Definition answer_query_safety_wit_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition answer_query_safety_wit_2 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition answer_query_safety_wit_3 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "lo" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((hi * 2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (hi * 2 )) ”
.

Definition answer_query_safety_wit_4 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "lo" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition answer_query_safety_wit_5 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition answer_query_safety_wit_5_split_goal_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition answer_query_safety_wit_5_split_goal_2 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((INT64_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition answer_query_safety_wit_6 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((((hi - lo ) + 1 ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition answer_query_safety_wit_7 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((hi - lo ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((hi - lo ) + 1 )) ”
.

Definition answer_query_safety_wit_8 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((hi - lo ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (hi - lo )) ”
.

Definition answer_query_safety_wit_9 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition answer_query_safety_wit_10 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition answer_query_safety_wit_11 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH2 : (retval <= t)) (PreH3 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH4 : (lo < hi)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= 1000000)) (PreH11 : (1 <= t)) (PreH12 : (t <= 1000000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 1000000)) (PreH15 : (l <= lo)) (PreH16 : (lo <= ans)) (PreH17 : (ans <= hi)) (PreH18 : (hi <= 2000000)) (PreH19 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((t * m ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (t * m )) ”
.

Definition answer_query_safety_wit_12 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition answer_query_safety_wit_13 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition answer_query_safety_wit_14 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
).

Definition answer_query_safety_wit_14_split_goal_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
.

Definition answer_query_safety_wit_14_split_goal_2 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((INT64_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition answer_query_safety_wit_15 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition answer_query_entail_wit_1 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)),
  TT && emp 
|--
  EX (ans: Z) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= l) ”
  &&  “ (l <= 2000000) ”
  &&  “ (l <= ans) ”
  &&  “ (ans <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)),
  TT && emp 
|--
  EX (ans: Z) ,
  “ (l <= l) ”
  &&  “ (l <= 2000000) ”
  &&  “ (l <= ans) ”
  &&  “ (ans <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans ) ”
  &&  emp
).

Definition answer_query_entail_wit_2 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= (hi * 2 )) ”
  &&  “ ((hi * 2 ) <= 2000000) ”
  &&  “ (l <= ans_2) ”
  &&  “ (ans_2 <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (l <= (hi * 2 )) ”
  &&  “ ((hi * 2 ) <= 2000000) ”
  &&  “ (l <= ans_2) ”
  &&  “ (ans_2 <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
).

Definition answer_query_entail_wit_3 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((hi - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= l) ”
  &&  “ (l <= ans_2) ”
  &&  “ (ans_2 <= hi) ”
  &&  “ (hi <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((hi - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (l <= l) ”
  &&  “ (l <= ans_2) ”
  &&  “ (ans_2 <= hi) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
).

Definition answer_query_entail_wit_4 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= lo)) (PreH12 : (lo <= ans)) (PreH13 : (ans <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= lo) ”
  &&  “ (lo <= ans_2) ”
  &&  “ (ans_2 <= hi) ”
  &&  “ (hi <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= lo)) (PreH12 : (lo <= ans)) (PreH13 : (ans <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (lo <= ans_2) ”
  &&  “ (ans_2 <= hi) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
).

Definition answer_query_entail_wit_5_1 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= ans_2) ”
  &&  “ (ans_2 <= hi) ”
  &&  “ (hi <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (l <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= ans_2) ”
  &&  “ (ans_2 <= hi) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
).

Definition answer_query_entail_wit_5_2 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= lo) ”
  &&  “ (lo <= ans_2) ”
  &&  “ (ans_2 <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (lo <= ans_2) ”
  &&  “ (ans_2 <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
).

Definition answer_query_entail_wit_5_3 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= lo) ”
  &&  “ (lo <= ans_2) ”
  &&  “ (ans_2 <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > (t * m ))) (PreH2 : (retval_2 = (((((A + ((l - 1 ) * B ) ) + A ) + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ) * (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - l ) + 1 ) ) ÷ 2 ))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  EX (ans_2: Z) ,
  “ (lo <= ans_2) ”
  &&  “ (ans_2 <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans_2 ) ”
  &&  emp
).

Definition answer_query_return_wit_1 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  “ ((-1) <= lo) ”
  &&  “ (lo <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) lo ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) lo ) ”
  &&  emp
).

Definition answer_query_return_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) lo )
.

Definition answer_query_return_wit_2 :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)),
  TT && emp 
|--
  “ ((-1) <= (-1)) ”
  &&  “ ((-1) <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) (-1) ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)),
  TT && emp 
|--
  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) (-1) ) ”
  &&  emp
).

Definition answer_query_return_wit_2_split_goal_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (retval: Z)  (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1 ) * B ) ))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)),
  (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) (-1) )
.

Definition answer_query_partial_solve_wit_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 2000000) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  emp
.

Definition answer_query_partial_solve_wit_2 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (hi: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= hi)) (PreH12 : (hi <= 2000000)) (PreH13 : (l <= ans)) (PreH14 : (ans <= 2000000)) (PreH15 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= hi) ”
  &&  “ (hi <= 2000000) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= hi) ”
  &&  “ (hi <= 2000000) ”
  &&  “ (l <= ans) ”
  &&  “ (ans <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans ) ”
  &&  emp
.

Definition answer_query_partial_solve_wit_3_pure :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000) ”
  &&  “ (1 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (m <= INT64_MAX)) (PreH4 : (t <= INT64_MAX)) (PreH5 : (l <= INT64_MAX)) (PreH6 : (B <= INT64_MAX)) (PreH7 : (A <= INT64_MAX)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH9 : (hi >= INT64_MIN)) (PreH10 : (lo >= INT64_MIN)) (PreH11 : (m >= INT64_MIN)) (PreH12 : (t >= INT64_MIN)) (PreH13 : (l >= INT64_MIN)) (PreH14 : (B >= INT64_MIN)) (PreH15 : (A >= INT64_MIN)) (PreH16 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH17 : (lo < hi)) (PreH18 : (1 <= A)) (PreH19 : (A <= 1000000)) (PreH20 : (1 <= B)) (PreH21 : (B <= 1000000)) (PreH22 : (1 <= l)) (PreH23 : (l <= 1000000)) (PreH24 : (1 <= t)) (PreH25 : (t <= 1000000)) (PreH26 : (1 <= m)) (PreH27 : (m <= 1000000)) (PreH28 : (l <= lo)) (PreH29 : (lo <= ans)) (PreH30 : (ans <= hi)) (PreH31 : (hi <= 2000000)) (PreH32 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (1 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000) ”
).

Definition answer_query_partial_solve_wit_3_pure_split_goal_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (m <= INT64_MAX)) (PreH4 : (t <= INT64_MAX)) (PreH5 : (l <= INT64_MAX)) (PreH6 : (B <= INT64_MAX)) (PreH7 : (A <= INT64_MAX)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH9 : (hi >= INT64_MIN)) (PreH10 : (lo >= INT64_MIN)) (PreH11 : (m >= INT64_MIN)) (PreH12 : (t >= INT64_MIN)) (PreH13 : (l >= INT64_MIN)) (PreH14 : (B >= INT64_MIN)) (PreH15 : (A >= INT64_MIN)) (PreH16 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH17 : (lo < hi)) (PreH18 : (1 <= A)) (PreH19 : (A <= 1000000)) (PreH20 : (1 <= B)) (PreH21 : (B <= 1000000)) (PreH22 : (1 <= l)) (PreH23 : (l <= 1000000)) (PreH24 : (1 <= t)) (PreH25 : (t <= 1000000)) (PreH26 : (1 <= m)) (PreH27 : (m <= 1000000)) (PreH28 : (l <= lo)) (PreH29 : (lo <= ans)) (PreH30 : (ans <= hi)) (PreH31 : (hi <= 2000000)) (PreH32 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (1 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition answer_query_partial_solve_wit_3_pure_split_goal_2 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (m <= INT64_MAX)) (PreH4 : (t <= INT64_MAX)) (PreH5 : (l <= INT64_MAX)) (PreH6 : (B <= INT64_MAX)) (PreH7 : (A <= INT64_MAX)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH9 : (hi >= INT64_MIN)) (PreH10 : (lo >= INT64_MIN)) (PreH11 : (m >= INT64_MIN)) (PreH12 : (t >= INT64_MIN)) (PreH13 : (l >= INT64_MIN)) (PreH14 : (B >= INT64_MIN)) (PreH15 : (A >= INT64_MIN)) (PreH16 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH17 : (lo < hi)) (PreH18 : (1 <= A)) (PreH19 : (A <= 1000000)) (PreH20 : (1 <= B)) (PreH21 : (B <= 1000000)) (PreH22 : (1 <= l)) (PreH23 : (l <= 1000000)) (PreH24 : (1 <= t)) (PreH25 : (t <= 1000000)) (PreH26 : (1 <= m)) (PreH27 : (m <= 1000000)) (PreH28 : (l <= lo)) (PreH29 : (lo <= ans)) (PreH30 : (ans <= hi)) (PreH31 : (hi <= 2000000)) (PreH32 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000) ”
.

Definition answer_query_partial_solve_wit_3_aux :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000) ”
  &&  “ (lo < hi) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= lo) ”
  &&  “ (lo <= ans) ”
  &&  “ (ans <= hi) ”
  &&  “ (hi <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans ) ”
  &&  emp
.

Definition answer_query_partial_solve_wit_3 := answer_query_partial_solve_wit_3_pure -> answer_query_partial_solve_wit_3_aux.

Definition answer_query_partial_solve_wit_4_pure :=
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (l <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (m <= INT64_MAX)) (PreH4 : (t <= INT64_MAX)) (PreH5 : (l <= INT64_MAX)) (PreH6 : (B <= INT64_MAX)) (PreH7 : (A <= INT64_MAX)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH9 : (hi >= INT64_MIN)) (PreH10 : (lo >= INT64_MIN)) (PreH11 : (m >= INT64_MIN)) (PreH12 : (t >= INT64_MIN)) (PreH13 : (l >= INT64_MIN)) (PreH14 : (B >= INT64_MIN)) (PreH15 : (A >= INT64_MIN)) (PreH16 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH17 : (retval <= t)) (PreH18 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH19 : (lo < hi)) (PreH20 : (1 <= A)) (PreH21 : (A <= 1000000)) (PreH22 : (1 <= B)) (PreH23 : (B <= 1000000)) (PreH24 : (1 <= l)) (PreH25 : (l <= 1000000)) (PreH26 : (1 <= t)) (PreH27 : (t <= 1000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 1000000)) (PreH30 : (l <= lo)) (PreH31 : (lo <= ans)) (PreH32 : (ans <= hi)) (PreH33 : (hi <= 2000000)) (PreH34 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (l <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition answer_query_partial_solve_wit_4_pure_split_goal_1 :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (m <= INT64_MAX)) (PreH4 : (t <= INT64_MAX)) (PreH5 : (l <= INT64_MAX)) (PreH6 : (B <= INT64_MAX)) (PreH7 : (A <= INT64_MAX)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH9 : (hi >= INT64_MIN)) (PreH10 : (lo >= INT64_MIN)) (PreH11 : (m >= INT64_MIN)) (PreH12 : (t >= INT64_MIN)) (PreH13 : (l >= INT64_MIN)) (PreH14 : (B >= INT64_MIN)) (PreH15 : (A >= INT64_MIN)) (PreH16 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH17 : (retval <= t)) (PreH18 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH19 : (lo < hi)) (PreH20 : (1 <= A)) (PreH21 : (A <= 1000000)) (PreH22 : (1 <= B)) (PreH23 : (B <= 1000000)) (PreH24 : (1 <= l)) (PreH25 : (l <= 1000000)) (PreH26 : (1 <= t)) (PreH27 : (t <= 1000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 1000000)) (PreH30 : (l <= lo)) (PreH31 : (lo <= ans)) (PreH32 : (ans <= hi)) (PreH33 : (hi <= 2000000)) (PreH34 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "t" ) )) # Int64  |-> t)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (l <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition answer_query_partial_solve_wit_4_aux :=
forall (A: Z) (B: Z) (l: Z) (t: Z) (m: Z) (ans: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= t)) (PreH2 : (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) ))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000) ”
  &&  “ (retval <= t) ”
  &&  “ (retval = (A + (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) * B ) )) ”
  &&  “ (lo < hi) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= 1000000) ”
  &&  “ (1 <= t) ”
  &&  “ (t <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (l <= lo) ”
  &&  “ (lo <= ans) ”
  &&  “ (ans <= hi) ”
  &&  “ (hi <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) (l) (t))) (m)) ans ) ”
  &&  emp
.

Definition answer_query_partial_solve_wit_4 := answer_query_partial_solve_wit_4_pure -> answer_query_partial_solve_wit_4_aux.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full_shape out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval )) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH12 : (((@Zlength Z) (left_limits)) = n)) (PreH13 : (((@Zlength Z) (times)) = n)) (PreH14 : (((@Zlength Z) (maxima)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (retval) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval )) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH12 : (((@Zlength Z) (left_limits)) = n)) (PreH13 : (((@Zlength Z) (times)) = n)) (PreH14 : (((@Zlength Z) (maxima)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (retval) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))))),
  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full_shape out n )
|--
  EX (result: (@list Z)) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (result)) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) )) ”
  &&  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 0 result )
  **  (Int64Array.undef_seg out 0 n )
) \/
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (out: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))))),
  (Int64Array.full_shape out n )
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k (@nil Z) 0) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (Int64Array.undef_seg out 0 n )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (out: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))))),
  (Int64Array.full_shape out n )
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k (@nil Z) 0) )) ”
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (out: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))))),
  (Int64Array.full_shape out n )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (out: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth i queries inhabitant))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((Znth i left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant)))))) /\ ((Znth i times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth i queries inhabitant))))))) /\ ((Znth i maxima 0) = ((@snd (Z * Z) Z) ((Znth i queries inhabitant))))))),
  (Int64Array.full_shape out n )
|--
  (Int64Array.undef_seg out 0 n )
.

Definition solver_entail_wit_2 :=
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval )) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH12 : (((@Zlength Z) (left_limits)) = n)) (PreH13 : (((@Zlength Z) (times)) = n)) (PreH14 : (((@Zlength Z) (maxima)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (retval) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
|--
  EX (result_2: (@list Z)) ,
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant)))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (result_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result_2 0) )) ”
  &&  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 (i + 1 ) result_2 )
  **  (Int64Array.undef_seg out (i + 1 ) n )
) \/
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (result: (@list Z)) (i: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval )) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH12 : (((@Zlength Z) (left_limits)) = n)) (PreH13 : (((@Zlength Z) (times)) = n)) (PreH14 : (((@Zlength Z) (maxima)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k ((@app Z) (result) (((@cons Z) (retval) ((@nil Z))))) 0) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (result) (((@cons Z) (retval) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (result: (@list Z)) (i: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval )) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH12 : (((@Zlength Z) (left_limits)) = n)) (PreH13 : (((@Zlength Z) (times)) = n)) (PreH14 : (((@Zlength Z) (maxima)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k ((@app Z) (result) (((@cons Z) (retval) ((@nil Z))))) 0) ))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (result: (@list Z)) (i: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval )) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH12 : (((@Zlength Z) (left_limits)) = n)) (PreH13 : (((@Zlength Z) (times)) = n)) (PreH14 : (((@Zlength Z) (maxima)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (((@Zlength Z) (((@app Z) (result) (((@cons Z) (retval) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_return_wit_1 :=
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  EX (result_2: (@list Z)) ,
  “ (Spec A B queries result_2 ) ”
  &&  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full out n result_2 )
) \/
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  TT && emp 
|--
  “ (Spec A B queries result ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (n: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Spec A B queries result )
.

Definition solver_partial_solve_wit_1 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (i < n) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) )) ”
  &&  (((ql + (i * sizeof(INT64)))) # Int64  |-> (Znth i left_limits 0))
  **  (Int64Array.missing_i ql i 0 n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
.

Definition solver_partial_solve_wit_2 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (i < n) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) )) ”
  &&  (((qt + (i * sizeof(INT64)))) # Int64  |-> (Znth i times 0))
  **  (Int64Array.missing_i qt i 0 n times )
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
.

Definition solver_partial_solve_wit_3 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (i < n) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) )) ”
  &&  (((qm + (i * sizeof(INT64)))) # Int64  |-> (Znth i maxima 0))
  **  (Int64Array.missing_i qm i 0 n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
.

Definition solver_partial_solve_wit_4_pure :=
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((Znth i maxima 0) <= 1000000) ”
  &&  “ (1 <= (Znth i maxima 0)) ”
  &&  “ ((Znth i times 0) <= 1000000) ”
  &&  “ (1 <= (Znth i times 0)) ”
  &&  “ ((Znth i left_limits 0) <= 1000000) ”
  &&  “ (1 <= (Znth i left_limits 0)) ”
) \/
(
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (B <= INT64_MAX)) (PreH2 : (A <= INT64_MAX)) (PreH3 : (B >= INT64_MIN)) (PreH4 : (A >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH17 : (((@Zlength Z) (left_limits)) = n)) (PreH18 : (((@Zlength Z) (times)) = n)) (PreH19 : (((@Zlength Z) (maxima)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Z) (result)) = i)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1 <= (Znth i left_limits 0)) ”
  &&  “ ((Znth i left_limits 0) <= 1000000) ”
  &&  “ (1 <= (Znth i times 0)) ”
  &&  “ ((Znth i times 0) <= 1000000) ”
  &&  “ (1 <= (Znth i maxima 0)) ”
  &&  “ ((Znth i maxima 0) <= 1000000) ”
).

Definition solver_partial_solve_wit_4_pure_split_goal_1 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (B <= INT64_MAX)) (PreH2 : (A <= INT64_MAX)) (PreH3 : (B >= INT64_MIN)) (PreH4 : (A >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH17 : (((@Zlength Z) (left_limits)) = n)) (PreH18 : (((@Zlength Z) (times)) = n)) (PreH19 : (((@Zlength Z) (maxima)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Z) (result)) = i)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1 <= (Znth i left_limits 0)) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_2 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (B <= INT64_MAX)) (PreH2 : (A <= INT64_MAX)) (PreH3 : (B >= INT64_MIN)) (PreH4 : (A >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH17 : (((@Zlength Z) (left_limits)) = n)) (PreH18 : (((@Zlength Z) (times)) = n)) (PreH19 : (((@Zlength Z) (maxima)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Z) (result)) = i)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((Znth i left_limits 0) <= 1000000) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_3 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (B <= INT64_MAX)) (PreH2 : (A <= INT64_MAX)) (PreH3 : (B >= INT64_MIN)) (PreH4 : (A >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH17 : (((@Zlength Z) (left_limits)) = n)) (PreH18 : (((@Zlength Z) (times)) = n)) (PreH19 : (((@Zlength Z) (maxima)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Z) (result)) = i)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1 <= (Znth i times 0)) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_4 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (B <= INT64_MAX)) (PreH2 : (A <= INT64_MAX)) (PreH3 : (B >= INT64_MIN)) (PreH4 : (A >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH17 : (((@Zlength Z) (left_limits)) = n)) (PreH18 : (((@Zlength Z) (times)) = n)) (PreH19 : (((@Zlength Z) (maxima)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Z) (result)) = i)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((Znth i times 0) <= 1000000) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_5 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (B <= INT64_MAX)) (PreH2 : (A <= INT64_MAX)) (PreH3 : (B >= INT64_MIN)) (PreH4 : (A >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH17 : (((@Zlength Z) (left_limits)) = n)) (PreH18 : (((@Zlength Z) (times)) = n)) (PreH19 : (((@Zlength Z) (maxima)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Z) (result)) = i)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1 <= (Znth i maxima 0)) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_6 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (B <= INT64_MAX)) (PreH2 : (A <= INT64_MAX)) (PreH3 : (B >= INT64_MIN)) (PreH4 : (A >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH17 : (((@Zlength Z) (left_limits)) = n)) (PreH18 : (((@Zlength Z) (times)) = n)) (PreH19 : (((@Zlength Z) (maxima)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Z) (result)) = i)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "ql" ) )) # Ptr  |-> ql)
  **  ((( &( "qt" ) )) # Ptr  |-> qt)
  **  ((( &( "qm" ) )) # Ptr  |-> qm)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((Znth i maxima 0) <= 1000000) ”
.

Definition solver_partial_solve_wit_4_aux :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH9 : (((@Zlength Z) (left_limits)) = n)) (PreH10 : (((@Zlength Z) (times)) = n)) (PreH11 : (((@Zlength Z) (maxima)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Z) (result)) = i)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= (Znth i left_limits 0)) ”
  &&  “ ((Znth i left_limits 0) <= 1000000) ”
  &&  “ (1 <= (Znth i times 0)) ”
  &&  “ ((Znth i times 0) <= 1000000) ”
  &&  “ (1 <= (Znth i maxima 0)) ”
  &&  “ ((Znth i maxima 0) <= 1000000) ”
  &&  “ (i < n) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) )) ”
  &&  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
.

Definition solver_partial_solve_wit_4 := solver_partial_solve_wit_4_pure -> solver_partial_solve_wit_4_aux.

Definition solver_partial_solve_wit_5 :=
forall (queries: (@list ((Z * Z) * Z))) (left_limits: (@list Z)) (times: (@list Z)) (maxima: (@list Z)) (A: Z) (B: Z) (ql: Z) (qt: Z) (qm: Z) (n: Z) (out: Z) (result: (@list Z)) (i: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval )) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Z * Z) * Z)) (queries)))) (PreH12 : (((@Zlength Z) (left_limits)) = n)) (PreH13 : (((@Zlength Z) (times)) = n)) (PreH14 : (((@Zlength Z) (maxima)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) ))),
  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.seg out 0 i result )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((-1) <= retval) ”
  &&  “ (retval <= 2000000) ”
  &&  “ (QueryAnswer A B ((@pair (Z * Z) Z) (((@pair Z Z) ((Znth i left_limits 0)) ((Znth i times 0)))) ((Znth i maxima 0))) retval ) ”
  &&  “ (i < n) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength ((Z * Z) * Z)) (queries))) ”
  &&  “ (((@Zlength Z) (left_limits)) = n) ”
  &&  “ (((@Zlength Z) (times)) = n) ”
  &&  “ (((@Zlength Z) (maxima)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ (((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ (((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))) <= 1000000)) /\ (1 <= ((@snd (Z * Z) Z) ((Znth k queries inhabitant))))) /\ (((@snd (Z * Z) Z) ((Znth k queries inhabitant))) <= 1000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((Znth k left_limits 0) = ((@fst Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant)))))) /\ ((Znth k times 0) = ((@snd Z Z) (((@fst (Z * Z) Z) ((Znth k queries inhabitant))))))) /\ ((Znth k maxima 0) = ((@snd (Z * Z) Z) ((Znth k queries inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (QueryAnswer A B (Znth k queries inhabitant) (Znth k result 0) )) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full qm n maxima )
  **  (Int64Array.full qt n times )
  **  (Int64Array.full ql n left_limits )
  **  (Int64Array.seg out 0 i result )
.

Module Type VC_Correct.


Axiom proof_of_height_safety_wit_1 : height_safety_wit_1.
Axiom proof_of_height_safety_wit_2 : height_safety_wit_2.
Axiom proof_of_height_safety_wit_3 : height_safety_wit_3.
Axiom proof_of_height_safety_wit_4 : height_safety_wit_4.
Axiom proof_of_height_return_wit_1 : height_return_wit_1.
Axiom proof_of_range_sum_safety_wit_1 : range_sum_safety_wit_1.
Axiom proof_of_range_sum_safety_wit_2 : range_sum_safety_wit_2.
Axiom proof_of_range_sum_safety_wit_3 : range_sum_safety_wit_3.
Axiom proof_of_range_sum_safety_wit_4 : range_sum_safety_wit_4.
Axiom proof_of_range_sum_safety_wit_5 : range_sum_safety_wit_5.
Axiom proof_of_range_sum_safety_wit_6 : range_sum_safety_wit_6.
Axiom proof_of_range_sum_safety_wit_7 : range_sum_safety_wit_7.
Axiom proof_of_range_sum_return_wit_1 : range_sum_return_wit_1.
Axiom proof_of_range_sum_partial_solve_wit_1 : range_sum_partial_solve_wit_1.
Axiom proof_of_range_sum_partial_solve_wit_2 : range_sum_partial_solve_wit_2.
Axiom proof_of_answer_query_safety_wit_1 : answer_query_safety_wit_1.
Axiom proof_of_answer_query_safety_wit_2 : answer_query_safety_wit_2.
Axiom proof_of_answer_query_safety_wit_3 : answer_query_safety_wit_3.
Axiom proof_of_answer_query_safety_wit_4 : answer_query_safety_wit_4.
Axiom proof_of_answer_query_safety_wit_5 : answer_query_safety_wit_5.
Axiom proof_of_answer_query_safety_wit_6 : answer_query_safety_wit_6.
Axiom proof_of_answer_query_safety_wit_7 : answer_query_safety_wit_7.
Axiom proof_of_answer_query_safety_wit_8 : answer_query_safety_wit_8.
Axiom proof_of_answer_query_safety_wit_9 : answer_query_safety_wit_9.
Axiom proof_of_answer_query_safety_wit_10 : answer_query_safety_wit_10.
Axiom proof_of_answer_query_safety_wit_11 : answer_query_safety_wit_11.
Axiom proof_of_answer_query_safety_wit_12 : answer_query_safety_wit_12.
Axiom proof_of_answer_query_safety_wit_13 : answer_query_safety_wit_13.
Axiom proof_of_answer_query_safety_wit_14 : answer_query_safety_wit_14.
Axiom proof_of_answer_query_safety_wit_15 : answer_query_safety_wit_15.
Axiom proof_of_answer_query_entail_wit_1 : answer_query_entail_wit_1.
Axiom proof_of_answer_query_entail_wit_2 : answer_query_entail_wit_2.
Axiom proof_of_answer_query_entail_wit_3 : answer_query_entail_wit_3.
Axiom proof_of_answer_query_entail_wit_4 : answer_query_entail_wit_4.
Axiom proof_of_answer_query_entail_wit_5_1 : answer_query_entail_wit_5_1.
Axiom proof_of_answer_query_entail_wit_5_2 : answer_query_entail_wit_5_2.
Axiom proof_of_answer_query_entail_wit_5_3 : answer_query_entail_wit_5_3.
Axiom proof_of_answer_query_return_wit_1 : answer_query_return_wit_1.
Axiom proof_of_answer_query_return_wit_2 : answer_query_return_wit_2.
Axiom proof_of_answer_query_partial_solve_wit_1 : answer_query_partial_solve_wit_1.
Axiom proof_of_answer_query_partial_solve_wit_2 : answer_query_partial_solve_wit_2.
Axiom proof_of_answer_query_partial_solve_wit_3_pure : answer_query_partial_solve_wit_3_pure.
Axiom proof_of_answer_query_partial_solve_wit_3 : answer_query_partial_solve_wit_3.
Axiom proof_of_answer_query_partial_solve_wit_4_pure : answer_query_partial_solve_wit_4_pure.
Axiom proof_of_answer_query_partial_solve_wit_4 : answer_query_partial_solve_wit_4.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.

End VC_Correct.
