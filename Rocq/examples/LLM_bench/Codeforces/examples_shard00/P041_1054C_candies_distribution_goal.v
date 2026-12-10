From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P041_1054C_candies_distribution_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l_data: (@list Z)),
ALL (r_data: (@list Z)),
HoareFun ([i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as a)))) =>
  (“ (1 <= ((@Zlength Z) (l_data))) ”
  &&  “ (((@Zlength Z) (l_data)) <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = ((@Zlength Z) (l_data))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (l_data)))) -> ((0 <= (Znth i l_data 0)) /\ ((Znth i l_data 0) <= ((@Zlength Z) (l_data))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (r_data)))) -> ((0 <= (Znth i r_data 0)) /\ ((Znth i r_data 0) <= ((@Zlength Z) (l_data))))) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.undef_full a n )))
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as a)))) retval =>
(orp
  (EX (result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec l_data r_data ((@Some (@list Z)) (result)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n result ))
  (EX (post: (@list Z)) ,
  “ (retval = 0) ”
  &&  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n post ))))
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
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z)  (PreH1 : (1 <= ((@Zlength Z) (l_data)))) (PreH2 : (((@Zlength Z) (l_data)) <= 1000)) (PreH3 : (((@Zlength Z) (r_data)) = ((@Zlength Z) (l_data)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (l_data)))) -> ((0 <= (Znth i l_data 0)) /\ ((Znth i l_data 0) <= ((@Zlength Z) (l_data)))))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (r_data)))) -> ((0 <= (Znth i r_data 0)) /\ ((Znth i r_data 0) <= ((@Zlength Z) (l_data)))))) (PreH6 : (n = ((@Zlength Z) (l_data)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.undef_full a n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (prefix) (((@cons Z) (((n - (Znth i l_data 0) ) - (Znth i r_data 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (prefix) (((@cons Z) (((n - (Znth i l_data 0) ) - (Znth i r_data 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
|--
  “ (((n - (Znth i l_data 0) ) - (Znth i r_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - (Znth i l_data 0) ) - (Znth i r_data 0) )) ”
.

Definition solver_safety_wit_5 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.full l n l_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
|--
  “ ((n - (Znth i l_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - (Znth i l_data 0) )) ”
.

Definition solver_safety_wit_6 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  ((( &( "cr" ) )) # Int  |->_)
  **  ((( &( "cl" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  ((( &( "cl" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cr" ) )) # Int  |-> 0)
  **  ((( &( "cl" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> (cl + 0 ))
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> (cl + 0 ))
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> (cl + 1 ))
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> (cl + 1 ))
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((cl + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cl + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((cl + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cl + 0 )) ”
.

Definition solver_safety_wit_16 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> (cr + 0 ))
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> (cr + 0 ))
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> (cr + 1 ))
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> (cr + 1 ))
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((cr + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cr + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((cr + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cr + 0 )) ”
.

Definition solver_safety_wit_24 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= i)) (PreH15 : (0 <= cr)) (PreH16 : (cr <= (j - (i + 1 ) ))) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i i cl )) (PreH19 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cl <> (Znth i l_data 0))) (PreH2 : ((Znth i candidate 0) >= 1)) (PreH3 : (j >= n)) (PreH4 : (n = ((@Zlength Z) (l_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (r_data)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH10 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= cl)) (PreH16 : (cl <= i)) (PreH17 : (0 <= cr)) (PreH18 : (cr <= (j - (i + 1 ) ))) (PreH19 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH20 : (CandyLeftCount candidate i i cl )) (PreH21 : (CandyRightCount candidate i j cr )),
  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full r n r_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_26 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth i candidate 0) < 1)) (PreH2 : (j >= n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_27 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr <> (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # Int  |-> cl)
  **  ((( &( "cr" ) )) # Int  |-> cr)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_28 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr = (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr = (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z)  (PreH1 : (1 <= ((@Zlength Z) (l_data)))) (PreH2 : (((@Zlength Z) (l_data)) <= 1000)) (PreH3 : (((@Zlength Z) (r_data)) = ((@Zlength Z) (l_data)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (l_data)))) -> ((0 <= (Znth i l_data 0)) /\ ((Znth i l_data 0) <= ((@Zlength Z) (l_data)))))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (r_data)))) -> ((0 <= (Znth i r_data 0)) /\ ((Znth i r_data 0) <= ((@Zlength Z) (l_data)))))) (PreH6 : (n = ((@Zlength Z) (l_data)))),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.undef_full a n )
|--
  EX (prefix: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (CandyCandidatePrefix n l_data r_data 0 prefix ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 0 prefix )
  **  (IntArray.undef_seg a 0 n )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (l_data)))) (PreH2 : (((@Zlength Z) (l_data)) <= 1000)) (PreH3 : (((@Zlength Z) (r_data)) = ((@Zlength Z) (l_data)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (l_data)))) -> ((0 <= (Znth i l_data 0)) /\ ((Znth i l_data 0) <= ((@Zlength Z) (l_data)))))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (r_data)))) -> ((0 <= (Znth i r_data 0)) /\ ((Znth i r_data 0) <= ((@Zlength Z) (l_data)))))) (PreH6 : (n = ((@Zlength Z) (l_data)))),
  TT && emp 
|--
  “ (CandyCandidatePrefix n l_data r_data 0 (@nil Z) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (l_data)))) (PreH2 : (((@Zlength Z) (l_data)) <= 1000)) (PreH3 : (((@Zlength Z) (r_data)) = ((@Zlength Z) (l_data)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (l_data)))) -> ((0 <= (Znth i l_data 0)) /\ ((Znth i l_data 0) <= ((@Zlength Z) (l_data)))))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (r_data)))) -> ((0 <= (Znth i r_data 0)) /\ ((Znth i r_data 0) <= ((@Zlength Z) (l_data)))))) (PreH6 : (n = ((@Zlength Z) (l_data)))),
  (CandyCandidatePrefix n l_data r_data 0 (@nil Z) )
.

Definition solver_entail_wit_2 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.seg a 0 (i + 1 ) ((@app Z) (prefix) (((@cons Z) (((n - (Znth i l_data 0) ) - (Znth i r_data 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
|--
  EX (prefix_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (CandyCandidatePrefix n l_data r_data (i + 1 ) prefix_2 ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 (i + 1 ) prefix_2 )
  **  (IntArray.undef_seg a (i + 1 ) n )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  TT && emp 
|--
  “ (CandyCandidatePrefix n l_data r_data (i + 1 ) ((@app Z) (prefix) (((@cons Z) (((n - (Znth i l_data 0) ) - (Znth i r_data 0) )) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (CandyCandidatePrefix n l_data r_data (i + 1 ) ((@app Z) (prefix) (((@cons Z) (((n - (Znth i l_data 0) ) - (Znth i r_data 0) )) ((@nil Z))))) )
.

Definition solver_entail_wit_3 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
|--
  EX (candidate: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate 0 ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  TT && emp 
|--
  “ (CandyCheckedPrefix l_data r_data prefix 0 ) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n prefix ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (CandyCheckedPrefix l_data r_data prefix 0 )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (CandyCandidatePrefix n l_data r_data n prefix )
.

Definition solver_entail_wit_4 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  EX (candidate_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = 0) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate_2 i ) ”
  &&  “ (CandyLeftCount candidate_2 i 0 0 ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate_2 )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  TT && emp 
|--
  “ (CandyLeftCount candidate i 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  (CandyLeftCount candidate i 0 0 )
.

Definition solver_entail_wit_5_1 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  EX (candidate_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (0 <= (cl + 0 )) ”
  &&  “ ((cl + 0 ) <= (j + 1 )) ”
  &&  “ (cr = 0) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate_2 i ) ”
  &&  “ (CandyLeftCount candidate_2 i (j + 1 ) (cl + 0 ) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate_2 )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  TT && emp 
|--
  “ (CandyLeftCount candidate i (j + 1 ) (cl + 0 ) ) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (CandyLeftCount candidate i (j + 1 ) (cl + 0 ) )
.

Definition solver_entail_wit_5_2 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  EX (candidate_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (0 <= (cl + 1 )) ”
  &&  “ ((cl + 1 ) <= (j + 1 )) ”
  &&  “ (cr = 0) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate_2 i ) ”
  &&  “ (CandyLeftCount candidate_2 i (j + 1 ) (cl + 1 ) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate_2 )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  TT && emp 
|--
  “ (CandyLeftCount candidate i (j + 1 ) (cl + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= j)) (PreH16 : (cr = 0)) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i j cl )),
  (CandyLeftCount candidate i (j + 1 ) (cl + 1 ) )
.

Definition solver_entail_wit_6 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  EX (candidate_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= cr) ”
  &&  “ (cr <= ((i + 1 ) - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate_2 i ) ”
  &&  “ (CandyLeftCount candidate_2 i i cl ) ”
  &&  “ (CandyRightCount candidate_2 i (i + 1 ) cr ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate_2 )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  TT && emp 
|--
  “ (CandyRightCount candidate i (i + 1 ) 0 ) ”
  &&  “ (CandyLeftCount candidate i i cl ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  (CandyRightCount candidate i (i + 1 ) 0 )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  (CandyLeftCount candidate i i cl )
.

Definition solver_entail_wit_7_1 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  EX (candidate_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= (cr + 0 )) ”
  &&  “ ((cr + 0 ) <= ((j + 1 ) - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate_2 i ) ”
  &&  “ (CandyLeftCount candidate_2 i i cl ) ”
  &&  “ (CandyRightCount candidate_2 i (j + 1 ) (cr + 0 ) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate_2 )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  TT && emp 
|--
  “ (CandyRightCount candidate i (j + 1 ) (cr + 0 ) ) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) <= (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (CandyRightCount candidate i (j + 1 ) (cr + 0 ) )
.

Definition solver_entail_wit_7_2 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  EX (candidate_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= (cr + 1 )) ”
  &&  “ ((cr + 1 ) <= ((j + 1 ) - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate_2 i ) ”
  &&  “ (CandyLeftCount candidate_2 i i cl ) ”
  &&  “ (CandyRightCount candidate_2 i (j + 1 ) (cr + 1 ) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate_2 )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  TT && emp 
|--
  “ (CandyRightCount candidate i (j + 1 ) (cr + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth j candidate 0) > (Znth i candidate 0))) (PreH2 : (j < n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (CandyRightCount candidate i (j + 1 ) (cr + 1 ) )
.

Definition solver_entail_wit_8 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr = (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
|--
  EX (candidate_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate_2 (i + 1 ) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate_2 )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr = (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  TT && emp 
|--
  “ (CandyCheckedPrefix l_data r_data candidate (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr = (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  (CandyCheckedPrefix l_data r_data candidate (i + 1 ) )
.

Definition solver_return_wit_1 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  EX (result: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (Spec l_data r_data ((@Some (@list Z)) (result)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n result )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  TT && emp 
|--
  “ (Spec l_data r_data ((@Some (@list Z)) (candidate)) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (CandyCheckedPrefix l_data r_data candidate i )),
  (Spec l_data r_data ((@Some (@list Z)) (candidate)) )
.

Definition solver_return_wit_2 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cl <> (Znth i l_data 0))) (PreH2 : ((Znth i candidate 0) >= 1)) (PreH3 : (j >= n)) (PreH4 : (n = ((@Zlength Z) (l_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (r_data)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH10 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= cl)) (PreH16 : (cl <= i)) (PreH17 : (0 <= cr)) (PreH18 : (cr <= (j - (i + 1 ) ))) (PreH19 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH20 : (CandyLeftCount candidate i i cl )) (PreH21 : (CandyRightCount candidate i j cr )),
  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
  **  (IntArray.full r n r_data )
|--
  EX (post: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n post )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cl <> (Znth i l_data 0))) (PreH2 : ((Znth i candidate 0) >= 1)) (PreH3 : (j >= n)) (PreH4 : (n = ((@Zlength Z) (l_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (r_data)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH10 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= cl)) (PreH16 : (cl <= i)) (PreH17 : (0 <= cr)) (PreH18 : (cr <= (j - (i + 1 ) ))) (PreH19 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH20 : (CandyLeftCount candidate i i cl )) (PreH21 : (CandyRightCount candidate i j cr )),
  TT && emp 
|--
  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cl <> (Znth i l_data 0))) (PreH2 : ((Znth i candidate 0) >= 1)) (PreH3 : (j >= n)) (PreH4 : (n = ((@Zlength Z) (l_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (r_data)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH10 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= cl)) (PreH16 : (cl <= i)) (PreH17 : (0 <= cr)) (PreH18 : (cr <= (j - (i + 1 ) ))) (PreH19 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH20 : (CandyLeftCount candidate i i cl )) (PreH21 : (CandyRightCount candidate i j cr )),
  (Spec l_data r_data (@None (@list Z)) )
.

Definition solver_return_wit_3 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth i candidate 0) < 1)) (PreH2 : (j >= n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  EX (post: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n post )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth i candidate 0) < 1)) (PreH2 : (j >= n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  TT && emp 
|--
  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth i candidate 0) < 1)) (PreH2 : (j >= n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (Spec l_data r_data (@None (@list Z)) )
.

Definition solver_return_wit_4 :=
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr <> (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
|--
  EX (post: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n post )
) \/
(
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr <> (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  TT && emp 
|--
  “ (Spec l_data r_data (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_4_split_goal_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cr <> (Znth i r_data 0))) (PreH2 : (cl = (Znth i l_data 0))) (PreH3 : ((Znth i candidate 0) >= 1)) (PreH4 : (j >= n)) (PreH5 : (n = ((@Zlength Z) (l_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (r_data)) = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH11 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= i)) (PreH18 : (0 <= cr)) (PreH19 : (cr <= (j - (i + 1 ) ))) (PreH20 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH21 : (CandyLeftCount candidate i i cl )) (PreH22 : (CandyRightCount candidate i j cr )),
  (Spec l_data r_data (@None (@list Z)) )
.

Definition solver_partial_solve_wit_1 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CandyCandidatePrefix n l_data r_data i prefix ) ”
  &&  (((l + (i * sizeof(INT)))) # Int  |-> (Znth i l_data 0))
  **  (IntArray.missing_i l i 0 n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
.

Definition solver_partial_solve_wit_2 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CandyCandidatePrefix n l_data r_data i prefix ) ”
  &&  (((r + (i * sizeof(INT)))) # Int  |-> (Znth i r_data 0))
  **  (IntArray.missing_i r i 0 n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
.

Definition solver_partial_solve_wit_3 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (CandyCandidatePrefix n l_data r_data i prefix )),
  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.seg a 0 i prefix )
  **  (IntArray.undef_seg a i n )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (CandyCandidatePrefix n l_data r_data i prefix ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg a (i + 1 ) n )
  **  (IntArray.full r n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.seg a 0 i prefix )
.

Definition solver_partial_solve_wit_4 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j < i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (j < i) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= j) ”
  &&  “ (cr = 0) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate i ) ”
  &&  “ (CandyLeftCount candidate i j cl ) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |-> (Znth j candidate 0))
  **  (IntArray.missing_i a j 0 n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
.

Definition solver_partial_solve_wit_5 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j < i)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= j)) (PreH15 : (cr = 0)) (PreH16 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH17 : (CandyLeftCount candidate i j cl )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (j < i) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= j) ”
  &&  “ (cr = 0) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate i ) ”
  &&  “ (CandyLeftCount candidate i j cl ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i candidate 0))
  **  (IntArray.missing_i a i 0 n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
.

Definition solver_partial_solve_wit_6 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= i)) (PreH15 : (0 <= cr)) (PreH16 : (cr <= (j - (i + 1 ) ))) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i i cl )) (PreH19 : (CandyRightCount candidate i j cr )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (j < n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= cr) ”
  &&  “ (cr <= (j - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate i ) ”
  &&  “ (CandyLeftCount candidate i i cl ) ”
  &&  “ (CandyRightCount candidate i j cr ) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |-> (Znth j candidate 0))
  **  (IntArray.missing_i a j 0 n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
.

Definition solver_partial_solve_wit_7 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j < n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= i)) (PreH15 : (0 <= cr)) (PreH16 : (cr <= (j - (i + 1 ) ))) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i i cl )) (PreH19 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ (j < n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= cr) ”
  &&  “ (cr <= (j - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate i ) ”
  &&  “ (CandyLeftCount candidate i i cl ) ”
  &&  “ (CandyRightCount candidate i j cr ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i candidate 0))
  **  (IntArray.missing_i a i 0 n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
.

Definition solver_partial_solve_wit_8 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (j >= n)) (PreH2 : (n = ((@Zlength Z) (l_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (r_data)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH8 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= cl)) (PreH14 : (cl <= i)) (PreH15 : (0 <= cr)) (PreH16 : (cr <= (j - (i + 1 ) ))) (PreH17 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH18 : (CandyLeftCount candidate i i cl )) (PreH19 : (CandyRightCount candidate i j cr )),
  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
  **  (IntArray.full a n candidate )
|--
  “ (j >= n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= cr) ”
  &&  “ (cr <= (j - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate i ) ”
  &&  “ (CandyLeftCount candidate i i cl ) ”
  &&  “ (CandyRightCount candidate i j cr ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i candidate 0))
  **  (IntArray.missing_i a i 0 n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
.

Definition solver_partial_solve_wit_9 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : ((Znth i candidate 0) >= 1)) (PreH2 : (j >= n)) (PreH3 : (n = ((@Zlength Z) (l_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (r_data)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH9 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= cl)) (PreH15 : (cl <= i)) (PreH16 : (0 <= cr)) (PreH17 : (cr <= (j - (i + 1 ) ))) (PreH18 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH19 : (CandyLeftCount candidate i i cl )) (PreH20 : (CandyRightCount candidate i j cr )),
  (IntArray.full a n candidate )
  **  (IntArray.full l n l_data )
  **  (IntArray.full r n r_data )
|--
  “ ((Znth i candidate 0) >= 1) ”
  &&  “ (j >= n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= cr) ”
  &&  “ (cr <= (j - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate i ) ”
  &&  “ (CandyLeftCount candidate i i cl ) ”
  &&  “ (CandyRightCount candidate i j cr ) ”
  &&  (((l + (i * sizeof(INT)))) # Int  |-> (Znth i l_data 0))
  **  (IntArray.missing_i l i 0 n l_data )
  **  (IntArray.full a n candidate )
  **  (IntArray.full r n r_data )
.

Definition solver_partial_solve_wit_10 :=
forall (l_data: (@list Z)) (r_data: (@list Z)) (n: Z) (l: Z) (r: Z) (a: Z) (candidate: (@list Z)) (i: Z) (j: Z) (cl: Z) (cr: Z)  (PreH1 : (cl = (Znth i l_data 0))) (PreH2 : ((Znth i candidate 0) >= 1)) (PreH3 : (j >= n)) (PreH4 : (n = ((@Zlength Z) (l_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (r_data)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n)))) (PreH10 : (CandyCandidatePrefix n l_data r_data n candidate )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= j)) (PreH14 : (j <= n)) (PreH15 : (0 <= cl)) (PreH16 : (cl <= i)) (PreH17 : (0 <= cr)) (PreH18 : (cr <= (j - (i + 1 ) ))) (PreH19 : (CandyCheckedPrefix l_data r_data candidate i )) (PreH20 : (CandyLeftCount candidate i i cl )) (PreH21 : (CandyRightCount candidate i j cr )),
  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
  **  (IntArray.full r n r_data )
|--
  “ (cl = (Znth i l_data 0)) ”
  &&  “ ((Znth i candidate 0) >= 1) ”
  &&  “ (j >= n) ”
  &&  “ (n = ((@Zlength Z) (l_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (r_data)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k l_data 0)) /\ ((Znth k l_data 0) <= n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k r_data 0)) /\ ((Znth k r_data 0) <= n))) ”
  &&  “ (CandyCandidatePrefix n l_data r_data n candidate ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= i) ”
  &&  “ (0 <= cr) ”
  &&  “ (cr <= (j - (i + 1 ) )) ”
  &&  “ (CandyCheckedPrefix l_data r_data candidate i ) ”
  &&  “ (CandyLeftCount candidate i i cl ) ”
  &&  “ (CandyRightCount candidate i j cr ) ”
  &&  (((r + (i * sizeof(INT)))) # Int  |-> (Znth i r_data 0))
  **  (IntArray.missing_i r i 0 n r_data )
  **  (IntArray.full l n l_data )
  **  (IntArray.full a n candidate )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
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

End VC_Correct.
