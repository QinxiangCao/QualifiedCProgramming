From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.minimal_representation.minimal_representation_lib.
Local Open Scope sac.

Module Specs.
Module minimal_representation.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (best: Z),
HoareFun ([ * i32; i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.undef_full out n )))
  (fun '((_ as a), ((_ as n), (_ as out))) retval =>
  (“ (MRFirstMinimalRotationAt l retval ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full out n (MRRotation (l) (retval)) )))
  F.
End minimal_representation.
End Specs.

Module FnPtrSpec.
Module minimal_representation.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimal_representation" ) ) Specs.minimal_representation.default.
End minimal_representation.
End FnPtrSpec.

(*----- Function minimal_representation -----*)

Definition minimal_representation_safety_wit_1 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (0 <= best)) (PreH5 : (best < n)) (PreH6 : (MRFirstMinimalRotationAt l best )),
  ((( &( "p" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "b" ) ) 2000 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full a n l )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_2 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((n + p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + p )) ”
.

Definition minimal_representation_safety_wit_3 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) n ((n + p ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) ((n + p ) + 1 ) (2 * n ) )
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition minimal_representation_safety_wit_4 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) n ((n + p ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) ((n + p ) + 1 ) (2 * n ) )
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_safety_wit_5 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) p n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_6 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) p n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_safety_wit_7 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) p n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_8 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ False ”
.

Definition minimal_representation_safety_wit_9 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (j < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ False ”
.

Definition minimal_representation_safety_wit_10 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_11 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (j < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_12 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (i <> j)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (MRFirstMinimalRotationAt l best )) (PreH15 : (MRCandidateState l best i j )) (PreH16 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition minimal_representation_safety_wit_13 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (i <> j)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (MRFirstMinimalRotationAt l best )) (PreH15 : (MRCandidateState l best i j )) (PreH16 : (MRRotationPrefixEq l i j k )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((i + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + k )) ”
.

Definition minimal_representation_safety_wit_14 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) = (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (i <> j)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )) (PreH17 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition minimal_representation_safety_wit_15 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) = (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (i <> j)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )) (PreH17 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_safety_wit_16 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k <> n)) (PreH2 : (k >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (i <> j)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )) (PreH17 : (MRRotationPrefixEq l i j k )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ False ”
.

Definition minimal_representation_safety_wit_17 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k = n)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )) (PreH18 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ False ”
.

Definition minimal_representation_safety_wit_18 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k <> n)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )) (PreH18 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition minimal_representation_safety_wit_19 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k <> n)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )) (PreH18 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((i + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + k )) ”
.

Definition minimal_representation_safety_wit_20 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) > (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k <> n)) (PreH3 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (0 <= best)) (PreH9 : (best < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (i <> j)) (PreH15 : (0 <= k)) (PreH16 : (k <= n)) (PreH17 : (MRFirstMinimalRotationAt l best )) (PreH18 : (MRCandidateState l best i j )) (PreH19 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (((i + k ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + k ) + 1 )) ”
.

Definition minimal_representation_safety_wit_21 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) > (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k <> n)) (PreH3 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (0 <= best)) (PreH9 : (best < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (i <> j)) (PreH15 : (0 <= k)) (PreH16 : (k <= n)) (PreH17 : (MRFirstMinimalRotationAt l best )) (PreH18 : (MRCandidateState l best i j )) (PreH19 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((i + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + k )) ”
.

Definition minimal_representation_safety_wit_22 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) > (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k <> n)) (PreH3 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (0 <= best)) (PreH9 : (best < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (i <> j)) (PreH15 : (0 <= k)) (PreH16 : (k <= n)) (PreH17 : (MRFirstMinimalRotationAt l best )) (PreH18 : (MRCandidateState l best i j )) (PreH19 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_safety_wit_23 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (((i + k ) + 1 ) = j)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) > (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> ((i + k ) + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((((i + k ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + k ) + 1 ) + 1 )) ”
.

Definition minimal_representation_safety_wit_24 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (((i + k ) + 1 ) = j)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) > (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> ((i + k ) + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_safety_wit_25 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <= (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k <> n)) (PreH3 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (0 <= best)) (PreH9 : (best < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (i <> j)) (PreH15 : (0 <= k)) (PreH16 : (k <= n)) (PreH17 : (MRFirstMinimalRotationAt l best )) (PreH18 : (MRCandidateState l best i j )) (PreH19 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (((j + k ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j + k ) + 1 )) ”
.

Definition minimal_representation_safety_wit_26 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <= (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k <> n)) (PreH3 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (0 <= best)) (PreH9 : (best < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (i <> j)) (PreH15 : (0 <= k)) (PreH16 : (k <= n)) (PreH17 : (MRFirstMinimalRotationAt l best )) (PreH18 : (MRCandidateState l best i j )) (PreH19 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition minimal_representation_safety_wit_27 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <= (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k <> n)) (PreH3 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (0 <= best)) (PreH9 : (best < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (i <> j)) (PreH15 : (0 <= k)) (PreH16 : (k <= n)) (PreH17 : (MRFirstMinimalRotationAt l best )) (PreH18 : (MRCandidateState l best i j )) (PreH19 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_safety_wit_28 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i = ((j + k ) + 1 ))) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <= (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> ((j + k ) + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ ((((j + k ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((j + k ) + 1 ) + 1 )) ”
.

Definition minimal_representation_safety_wit_29 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i = ((j + k ) + 1 ))) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <= (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> ((j + k ) + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_safety_wit_30 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_31 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_32 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_33 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimal_representation_safety_wit_34 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 k ((@sublist Z) (0) (k) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out k n )
|--
  “ ((best + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best + k )) ”
.

Definition minimal_representation_safety_wit_35 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (k) ((MRRotation (l) (best))))) (((@cons Z) ((Znth (best + k ) ((@app Z) (l) (l)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (k + 1 ) n )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition minimal_representation_safety_wit_36 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (k) ((MRRotation (l) (best))))) (((@cons Z) ((Znth (best + k ) ((@app Z) (l) (l)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (k + 1 ) n )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "p" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimal_representation_entail_wit_1 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (0 <= best)) (PreH5 : (best < n)) (PreH6 : (MRFirstMinimalRotationAt l best )),
  (IntArray.undef_full ( &( "b" ) ) 2000 )
  **  (IntArray.full a n l )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 0 ((@sublist Z) (0) (0) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) 0 n )
  **  (IntArray.seg ( &( "b" ) ) n (n + 0 ) ((@sublist Z) (0) (0) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + 0 ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (0 <= best)) (PreH5 : (best < n)) (PreH6 : (MRFirstMinimalRotationAt l best )),
  (IntArray.undef_full ( &( "b" ) ) 2000 )
|--
  “ (((@sublist Z) (0) (0) (l)) = (@nil Z)) ”
  &&  (IntArray.undef_seg ( &( "b" ) ) 0 n )
  **  (IntArray.seg ( &( "b" ) ) n (n + 0 ) ((@sublist Z) (0) (0) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + 0 ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
).

Definition minimal_representation_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (0 <= best)) (PreH5 : (best < n)) (PreH6 : (MRFirstMinimalRotationAt l best )),
  (IntArray.undef_full ( &( "b" ) ) 2000 )
|--
  “ (((@sublist Z) (0) (0) (l)) = (@nil Z)) ”
.

Definition minimal_representation_entail_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (best: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (0 <= best)) (PreH5 : (best < n)) (PreH6 : (MRFirstMinimalRotationAt l best )),
  (IntArray.undef_full ( &( "b" ) ) 2000 )
|--
  (IntArray.undef_seg ( &( "b" ) ) 0 n )
  **  (IntArray.seg ( &( "b" ) ) n (n + 0 ) ((@sublist Z) (0) (0) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + 0 ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
.

Definition minimal_representation_entail_wit_2 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) n ((n + p ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) ((n + p ) + 1 ) (2 * n ) )
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@sublist Z) (0) ((p + 1 )) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.seg ( &( "b" ) ) n (n + (p + 1 ) ) ((@sublist Z) (0) ((p + 1 )) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + (p + 1 ) ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) n ((n + p ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
|--
  “ (((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((p + 1 )) (l))) ”
  &&  (IntArray.seg ( &( "b" ) ) n (n + (p + 1 ) ) ((@sublist Z) (0) ((p + 1 )) (l)) )
).

Definition minimal_representation_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) n ((n + p ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
|--
  “ (((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((p + 1 )) (l))) ”
.

Definition minimal_representation_entail_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (best: Z) (n: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) n ((n + p ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
|--
  (IntArray.seg ( &( "b" ) ) n (n + (p + 1 ) ) ((@sublist Z) (0) ((p + 1 )) (l)) )
.

Definition minimal_representation_entail_wit_3 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) p n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (2 * n )) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < (2 * n )) ”
  &&  “ (0 <> 1) ”
  &&  “ (0 < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best 0 1 ) ”
  &&  ((( &( "p" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (2 * n )) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < (2 * n )) ”
  &&  “ (0 <> 1) ”
  &&  “ (1 < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best 0 1 ) ”
  &&  ((( &( "p" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
.

Definition minimal_representation_entail_wit_4_1 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i j ) ”
  &&  “ (MRRotationPrefixEq l i j 0 ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  TT && emp 
|--
  “ (MRRotationPrefixEq l i j 0 ) ”
  &&  emp
).

Definition minimal_representation_entail_wit_4_1_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  (MRRotationPrefixEq l i j 0 )
.

Definition minimal_representation_entail_wit_4_2 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (j < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i j ) ”
  &&  “ (MRRotationPrefixEq l i j 0 ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (j < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  TT && emp 
|--
  “ (MRRotationPrefixEq l i j 0 ) ”
  &&  emp
).

Definition minimal_representation_entail_wit_4_2_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (j < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  (MRRotationPrefixEq l i j 0 )
.

Definition minimal_representation_entail_wit_5 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) = (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (i <> j)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )) (PreH17 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i j ) ”
  &&  “ (MRRotationPrefixEq l i j (k + 1 ) ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) = (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (i <> j)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )) (PreH17 : (MRRotationPrefixEq l i j k )),
  TT && emp 
|--
  “ (MRRotationPrefixEq l i j (k + 1 ) ) ”
  &&  emp
).

Definition minimal_representation_entail_wit_5_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) = (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (i <> j)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )) (PreH17 : (MRRotationPrefixEq l i j k )),
  (MRRotationPrefixEq l i j (k + 1 ) )
.

Definition minimal_representation_entail_wit_6_1 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (((i + k ) + 1 ) = j)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) > (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= (((i + k ) + 1 ) + 1 )) ”
  &&  “ ((((i + k ) + 1 ) + 1 ) < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ ((((i + k ) + 1 ) + 1 ) <> j) ”
  &&  “ ((((i + k ) + 1 ) + 1 ) < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best (((i + k ) + 1 ) + 1 ) j ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= (((i + k ) + 1 ) + 1 )) ”
  &&  “ ((((i + k ) + 1 ) + 1 ) < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ ((((i + k ) + 1 ) + 1 ) <> j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best (((i + k ) + 1 ) + 1 ) j ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
.

Definition minimal_representation_entail_wit_6_2 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (((i + k ) + 1 ) <> j)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) > (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= ((i + k ) + 1 )) ”
  &&  “ (((i + k ) + 1 ) < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (((i + k ) + 1 ) <> j) ”
  &&  “ (((i + k ) + 1 ) < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best ((i + k ) + 1 ) j ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= ((i + k ) + 1 )) ”
  &&  “ (((i + k ) + 1 ) < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (((i + k ) + 1 ) <> j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best ((i + k ) + 1 ) j ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
.

Definition minimal_representation_entail_wit_6_3 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i = ((j + k ) + 1 ))) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <= (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= (((j + k ) + 1 ) + 1 )) ”
  &&  “ ((((j + k ) + 1 ) + 1 ) < (2 * n )) ”
  &&  “ (i <> (((j + k ) + 1 ) + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i (((j + k ) + 1 ) + 1 ) ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= (((j + k ) + 1 ) + 1 )) ”
  &&  “ ((((j + k ) + 1 ) + 1 ) < (2 * n )) ”
  &&  “ (i <> (((j + k ) + 1 ) + 1 )) ”
  &&  “ ((((j + k ) + 1 ) + 1 ) < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i (((j + k ) + 1 ) + 1 ) ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
.

Definition minimal_representation_entail_wit_6_4 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i <> ((j + k ) + 1 ))) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <= (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k <> n)) (PreH4 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH5 : (k < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= best)) (PreH10 : (best < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (i <> j)) (PreH16 : (0 <= k)) (PreH17 : (k <= n)) (PreH18 : (MRFirstMinimalRotationAt l best )) (PreH19 : (MRCandidateState l best i j )) (PreH20 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= ((j + k ) + 1 )) ”
  &&  “ (((j + k ) + 1 ) < (2 * n )) ”
  &&  “ (i <> ((j + k ) + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i ((j + k ) + 1 ) ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= ((j + k ) + 1 )) ”
  &&  “ (((j + k ) + 1 ) < (2 * n )) ”
  &&  “ (i <> ((j + k ) + 1 )) ”
  &&  “ (((j + k ) + 1 ) < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i ((j + k ) + 1 ) ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
.

Definition minimal_representation_entail_wit_7_1 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i < j) -> (i = best)) ”
  &&  “ ((i >= j) -> (j = best)) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )),
  TT && emp 
|--
  “ ((i >= j) -> (j = best)) ”
  &&  emp
).

Definition minimal_representation_entail_wit_7_1_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )),
  ((i >= j) -> (j = best))
.

Definition minimal_representation_entail_wit_7_2 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i < j) -> (i = best)) ”
  &&  “ ((i >= j) -> (j = best)) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  TT && emp 
|--
  “ ((i < j) -> (i = best)) ”
  &&  emp
).

Definition minimal_representation_entail_wit_7_2_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= n)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * n ))) (PreH10 : (0 <= j)) (PreH11 : (j < (2 * n ))) (PreH12 : (i <> j)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )),
  ((i < j) -> (i = best))
.

Definition minimal_representation_entail_wit_7_3 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k = n)) (PreH2 : (k >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (0 <= best)) (PreH7 : (best < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (i <> j)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (MRFirstMinimalRotationAt l best )) (PreH16 : (MRCandidateState l best i j )) (PreH17 : (MRRotationPrefixEq l i j k )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i < j) -> (i = best)) ”
  &&  “ ((i >= j) -> (j = best)) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (i < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i < j) -> (i = best)) ”
  &&  “ ((i >= j) -> (j = best)) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n ))
.

Definition minimal_representation_entail_wit_8_1 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "p" ) )) # Int  |-> i)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  ((( &( "p" ) )) # Int  |-> best)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 0 ((@sublist Z) (0) (0) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out 0 n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z)) ”
  &&  emp
).

Definition minimal_representation_entail_wit_8_1_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z))
.

Definition minimal_representation_entail_wit_8_2 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "p" ) )) # Int  |-> i)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  ((( &( "p" ) )) # Int  |-> best)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 0 ((@sublist Z) (0) (0) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out 0 n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z)) ”
  &&  emp
).

Definition minimal_representation_entail_wit_8_2_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z))
.

Definition minimal_representation_entail_wit_8_3 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "p" ) )) # Int  |-> j)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  ((( &( "p" ) )) # Int  |-> best)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 0 ((@sublist Z) (0) (0) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out 0 n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z)) ”
  &&  emp
).

Definition minimal_representation_entail_wit_8_3_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (j < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z))
.

Definition minimal_representation_entail_wit_8_4 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  ((( &( "p" ) )) # Int  |-> j)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  ((( &( "p" ) )) # Int  |-> best)
  **  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 0 ((@sublist Z) (0) (0) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out 0 n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z)) ”
  &&  emp
).

Definition minimal_representation_entail_wit_8_4_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= j)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < (2 * n ))) (PreH9 : (0 <= j)) (PreH10 : (j < (2 * n ))) (PreH11 : (i <> j)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : ((i < j) -> (i = best))) (PreH16 : ((i >= j) -> (j = best))) (PreH17 : (MRFirstMinimalRotationAt l best )),
  (((@sublist Z) (0) (0) ((MRRotation (l) (best)))) = (@nil Z))
.

Definition minimal_representation_entail_wit_9 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (k) ((MRRotation (l) (best))))) (((@cons Z) ((Znth (best + k ) ((@app Z) (l) (l)) 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out (k + 1 ) n )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 (k + 1 ) ((@sublist Z) (0) ((k + 1 )) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out (k + 1 ) n )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (k) ((MRRotation (l) (best))))) (((@cons Z) ((Znth (best + k ) ((@app Z) (l) (l)) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((k + 1 )) ((MRRotation (l) (best))))) ”
  &&  emp
).

Definition minimal_representation_entail_wit_9_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (((@app Z) (((@sublist Z) (0) (k) ((MRRotation (l) (best))))) (((@cons Z) ((Znth (best + k ) ((@app Z) (l) (l)) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((k + 1 )) ((MRRotation (l) (best)))))
.

Definition minimal_representation_entail_wit_10 :=
(
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 k ((@sublist Z) (0) (k) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out k n )
|--
  “ (0 <= i) ”
  &&  “ (0 <= j) ”
  &&  “ (0 <= k) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full out n (MRRotation (l) (best)) )
  **  (IntArray.undef_full ( &( "b" ) ) 2000 )
) \/
(
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
|--
  “ (((@sublist Z) (0) (k) ((MRRotation (l) (best)))) = (MRRotation (l) (best))) ”
  &&  (IntArray.undef_full ( &( "b" ) ) 2000 )
).

Definition minimal_representation_entail_wit_10_split_goal_1 :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
|--
  “ (((@sublist Z) (0) (k) ((MRRotation (l) (best)))) = (MRRotation (l) (best))) ”
.

Definition minimal_representation_entail_wit_10_split_goal_spatial :=
forall (l: (@list Z)) (best: Z) (n: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
|--
  (IntArray.undef_full ( &( "b" ) ) 2000 )
.

Definition minimal_representation_return_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z) (p: Z)  (PreH1 : (0 <= i)) (PreH2 : (0 <= j)) (PreH3 : (0 <= k)) (PreH4 : (MRFirstMinimalRotationAt l p )),
  (IntArray.full a n l )
  **  (IntArray.full out n (MRRotation (l) (p)) )
|--
  “ (MRFirstMinimalRotationAt l p ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full out n (MRRotation (l) (p)) )
.

Definition minimal_representation_partial_solve_wit_1 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) p n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (p < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (((a + (p * sizeof(INT)))) # Int  |-> (Znth p l 0))
  **  (IntArray.missing_i a p 0 n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) p n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_2 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) p n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (p < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (((( &( "b" ) ) + (p * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 p ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_3 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (p < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (((a + (p * sizeof(INT)))) # Int  |-> (Znth p l 0))
  **  (IntArray.missing_i a p 0 n l )
  **  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_4 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (p: Z)  (PreH1 : (p < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= p)) (PreH8 : (p <= n)) (PreH9 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (n + p ) (2 * n ) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (p < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (((( &( "b" ) ) + ((n + p ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "b" ) ) ((n + p ) + 1 ) (2 * n ) )
  **  (IntArray.full a n l )
  **  (IntArray.seg ( &( "b" ) ) 0 (p + 1 ) ((@app Z) (((@sublist Z) (0) (p) (l))) (((@cons Z) ((Znth p l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "b" ) ) (p + 1 ) n )
  **  (IntArray.seg ( &( "b" ) ) n (n + p ) ((@sublist Z) (0) (p) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_5 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (i <> j)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (MRFirstMinimalRotationAt l best )) (PreH15 : (MRCandidateState l best i j )) (PreH16 : (MRRotationPrefixEq l i j k )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i j ) ”
  &&  “ (MRRotationPrefixEq l i j k ) ”
  &&  (((( &( "b" ) ) + ((i + k ) * sizeof(INT)))) # Int  |-> (Znth (i + k ) ((@app Z) (l) (l)) 0))
  **  (IntArray.missing_i ( &( "b" ) ) (i + k ) 0 (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_6 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (i <> j)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (MRFirstMinimalRotationAt l best )) (PreH15 : (MRCandidateState l best i j )) (PreH16 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i j ) ”
  &&  “ (MRRotationPrefixEq l i j k ) ”
  &&  (((( &( "b" ) ) + ((j + k ) * sizeof(INT)))) # Int  |-> (Znth (j + k ) ((@app Z) (l) (l)) 0))
  **  (IntArray.missing_i ( &( "b" ) ) (j + k ) 0 (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_7 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k <> n)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )) (PreH18 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (k <> n) ”
  &&  “ ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0)) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i j ) ”
  &&  “ (MRRotationPrefixEq l i j k ) ”
  &&  (((( &( "b" ) ) + ((i + k ) * sizeof(INT)))) # Int  |-> (Znth (i + k ) ((@app Z) (l) (l)) 0))
  **  (IntArray.missing_i ( &( "b" ) ) (i + k ) 0 (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_8 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k <> n)) (PreH2 : ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )) (PreH17 : (MRCandidateState l best i j )) (PreH18 : (MRRotationPrefixEq l i j k )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
|--
  “ (k <> n) ”
  &&  “ ((Znth (i + k ) ((@app Z) (l) (l)) 0) <> (Znth (j + k ) ((@app Z) (l) (l)) 0)) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  “ (MRCandidateState l best i j ) ”
  &&  “ (MRRotationPrefixEq l i j k ) ”
  &&  (((( &( "b" ) ) + ((j + k ) * sizeof(INT)))) # Int  |-> (Znth (j + k ) ((@app Z) (l) (l)) 0))
  **  (IntArray.missing_i ( &( "b" ) ) (j + k ) 0 (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.undef_full out n )
.

Definition minimal_representation_partial_solve_wit_9 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full a n l )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 k ((@sublist Z) (0) (k) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out k n )
|--
  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (((( &( "b" ) ) + ((best + k ) * sizeof(INT)))) # Int  |-> (Znth (best + k ) ((@app Z) (l) (l)) 0))
  **  (IntArray.missing_i ( &( "b" ) ) (best + k ) 0 (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 k ((@sublist Z) (0) (k) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out k n )
.

Definition minimal_representation_partial_solve_wit_10 :=
forall (l: (@list Z)) (best: Z) (a: Z) (n: Z) (out: Z) (i: Z) (j: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= best)) (PreH6 : (best < n)) (PreH7 : (0 <= best)) (PreH8 : (best < n)) (PreH9 : (0 <= i)) (PreH10 : (i < (2 * n ))) (PreH11 : (0 <= j)) (PreH12 : (j < (2 * n ))) (PreH13 : (i <> j)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (MRFirstMinimalRotationAt l best )),
  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 k ((@sublist Z) (0) (k) ((MRRotation (l) (best)))) )
  **  (IntArray.undef_seg out k n )
|--
  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * n )) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (2 * n )) ”
  &&  “ (i <> j) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (((out + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (k + 1 ) n )
  **  (IntArray.full ( &( "b" ) ) (2 * n ) ((@app Z) (l) (l)) )
  **  (IntArray.full a n l )
  **  (IntArray.undef_seg ( &( "b" ) ) (2 * n ) 2000 )
  **  (IntArray.seg out 0 k ((@sublist Z) (0) (k) ((MRRotation (l) (best)))) )
.

Module Type VC_Correct.


Axiom proof_of_minimal_representation_safety_wit_1 : minimal_representation_safety_wit_1.
Axiom proof_of_minimal_representation_safety_wit_2 : minimal_representation_safety_wit_2.
Axiom proof_of_minimal_representation_safety_wit_3 : minimal_representation_safety_wit_3.
Axiom proof_of_minimal_representation_safety_wit_4 : minimal_representation_safety_wit_4.
Axiom proof_of_minimal_representation_safety_wit_5 : minimal_representation_safety_wit_5.
Axiom proof_of_minimal_representation_safety_wit_6 : minimal_representation_safety_wit_6.
Axiom proof_of_minimal_representation_safety_wit_7 : minimal_representation_safety_wit_7.
Axiom proof_of_minimal_representation_safety_wit_8 : minimal_representation_safety_wit_8.
Axiom proof_of_minimal_representation_safety_wit_9 : minimal_representation_safety_wit_9.
Axiom proof_of_minimal_representation_safety_wit_10 : minimal_representation_safety_wit_10.
Axiom proof_of_minimal_representation_safety_wit_11 : minimal_representation_safety_wit_11.
Axiom proof_of_minimal_representation_safety_wit_12 : minimal_representation_safety_wit_12.
Axiom proof_of_minimal_representation_safety_wit_13 : minimal_representation_safety_wit_13.
Axiom proof_of_minimal_representation_safety_wit_14 : minimal_representation_safety_wit_14.
Axiom proof_of_minimal_representation_safety_wit_15 : minimal_representation_safety_wit_15.
Axiom proof_of_minimal_representation_safety_wit_16 : minimal_representation_safety_wit_16.
Axiom proof_of_minimal_representation_safety_wit_17 : minimal_representation_safety_wit_17.
Axiom proof_of_minimal_representation_safety_wit_18 : minimal_representation_safety_wit_18.
Axiom proof_of_minimal_representation_safety_wit_19 : minimal_representation_safety_wit_19.
Axiom proof_of_minimal_representation_safety_wit_20 : minimal_representation_safety_wit_20.
Axiom proof_of_minimal_representation_safety_wit_21 : minimal_representation_safety_wit_21.
Axiom proof_of_minimal_representation_safety_wit_22 : minimal_representation_safety_wit_22.
Axiom proof_of_minimal_representation_safety_wit_23 : minimal_representation_safety_wit_23.
Axiom proof_of_minimal_representation_safety_wit_24 : minimal_representation_safety_wit_24.
Axiom proof_of_minimal_representation_safety_wit_25 : minimal_representation_safety_wit_25.
Axiom proof_of_minimal_representation_safety_wit_26 : minimal_representation_safety_wit_26.
Axiom proof_of_minimal_representation_safety_wit_27 : minimal_representation_safety_wit_27.
Axiom proof_of_minimal_representation_safety_wit_28 : minimal_representation_safety_wit_28.
Axiom proof_of_minimal_representation_safety_wit_29 : minimal_representation_safety_wit_29.
Axiom proof_of_minimal_representation_safety_wit_30 : minimal_representation_safety_wit_30.
Axiom proof_of_minimal_representation_safety_wit_31 : minimal_representation_safety_wit_31.
Axiom proof_of_minimal_representation_safety_wit_32 : minimal_representation_safety_wit_32.
Axiom proof_of_minimal_representation_safety_wit_33 : minimal_representation_safety_wit_33.
Axiom proof_of_minimal_representation_safety_wit_34 : minimal_representation_safety_wit_34.
Axiom proof_of_minimal_representation_safety_wit_35 : minimal_representation_safety_wit_35.
Axiom proof_of_minimal_representation_safety_wit_36 : minimal_representation_safety_wit_36.
Axiom proof_of_minimal_representation_entail_wit_1 : minimal_representation_entail_wit_1.
Axiom proof_of_minimal_representation_entail_wit_2 : minimal_representation_entail_wit_2.
Axiom proof_of_minimal_representation_entail_wit_3 : minimal_representation_entail_wit_3.
Axiom proof_of_minimal_representation_entail_wit_4_1 : minimal_representation_entail_wit_4_1.
Axiom proof_of_minimal_representation_entail_wit_4_2 : minimal_representation_entail_wit_4_2.
Axiom proof_of_minimal_representation_entail_wit_5 : minimal_representation_entail_wit_5.
Axiom proof_of_minimal_representation_entail_wit_6_1 : minimal_representation_entail_wit_6_1.
Axiom proof_of_minimal_representation_entail_wit_6_2 : minimal_representation_entail_wit_6_2.
Axiom proof_of_minimal_representation_entail_wit_6_3 : minimal_representation_entail_wit_6_3.
Axiom proof_of_minimal_representation_entail_wit_6_4 : minimal_representation_entail_wit_6_4.
Axiom proof_of_minimal_representation_entail_wit_7_1 : minimal_representation_entail_wit_7_1.
Axiom proof_of_minimal_representation_entail_wit_7_2 : minimal_representation_entail_wit_7_2.
Axiom proof_of_minimal_representation_entail_wit_7_3 : minimal_representation_entail_wit_7_3.
Axiom proof_of_minimal_representation_entail_wit_8_1 : minimal_representation_entail_wit_8_1.
Axiom proof_of_minimal_representation_entail_wit_8_2 : minimal_representation_entail_wit_8_2.
Axiom proof_of_minimal_representation_entail_wit_8_3 : minimal_representation_entail_wit_8_3.
Axiom proof_of_minimal_representation_entail_wit_8_4 : minimal_representation_entail_wit_8_4.
Axiom proof_of_minimal_representation_entail_wit_9 : minimal_representation_entail_wit_9.
Axiom proof_of_minimal_representation_entail_wit_10 : minimal_representation_entail_wit_10.
Axiom proof_of_minimal_representation_return_wit_1 : minimal_representation_return_wit_1.
Axiom proof_of_minimal_representation_partial_solve_wit_1 : minimal_representation_partial_solve_wit_1.
Axiom proof_of_minimal_representation_partial_solve_wit_2 : minimal_representation_partial_solve_wit_2.
Axiom proof_of_minimal_representation_partial_solve_wit_3 : minimal_representation_partial_solve_wit_3.
Axiom proof_of_minimal_representation_partial_solve_wit_4 : minimal_representation_partial_solve_wit_4.
Axiom proof_of_minimal_representation_partial_solve_wit_5 : minimal_representation_partial_solve_wit_5.
Axiom proof_of_minimal_representation_partial_solve_wit_6 : minimal_representation_partial_solve_wit_6.
Axiom proof_of_minimal_representation_partial_solve_wit_7 : minimal_representation_partial_solve_wit_7.
Axiom proof_of_minimal_representation_partial_solve_wit_8 : minimal_representation_partial_solve_wit_8.
Axiom proof_of_minimal_representation_partial_solve_wit_9 : minimal_representation_partial_solve_wit_9.
Axiom proof_of_minimal_representation_partial_solve_wit_10 : minimal_representation_partial_solve_wit_10.

End VC_Correct.
