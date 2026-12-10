From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (IntArray.undef_full out (3 * n ) )))
  (fun '((_ as n), (_ as out)) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (Spec n (@None (((@list Z) * (@list Z)) * (@list Z))) ) ”
  &&  (IntArray.undef_full out (3 * n ) ))
  (EX (a: (@list Z))  (b: (@list Z))  (c: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec n ((@Some (((@list Z) * (@list Z)) * (@list Z))) (((@pair ((@list Z) * (@list Z)) (@list Z)) (((@pair (@list Z) (@list Z)) (a) (b))) (c)))) ) ”
  &&  (IntArray.full out (3 * n ) ((@app Z) (a) (((@app Z) (b) (c)))) ))))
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
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out (3 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out (3 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (out: Z)  (PreH1 : ((Z.land n 1) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out (3 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (out: Z)  (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out (3 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (out: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) (3 * n ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (out: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) (3 * n ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (out: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg out 0 i a )
  **  (IntArray.undef_seg out i (3 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  (IntArray.seg out n ((n + i ) + 1 ) ((@app Z) (b) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((n + i ) + 1 ) (3 * n ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  (IntArray.seg out n ((n + i ) + 1 ) ((@app Z) (b) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((n + i ) + 1 ) (3 * n ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (n + i ) b )
  **  (IntArray.undef_seg out (n + i ) (3 * n ) )
|--
  “ ((n + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + i )) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (n + i ) b )
  **  (IntArray.undef_seg out (n + i ) (3 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  (IntArray.seg out (2 * n ) (((2 * n ) + i ) + 1 ) ((@app Z) (c) (((@cons Z) (((2 * i ) % ( n ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg out (((2 * n ) + i ) + 1 ) (3 * n ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  (IntArray.seg out (2 * n ) (((2 * n ) + i ) + 1 ) ((@app Z) (c) (((@cons Z) (((2 * i ) % ( n ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg out (((2 * n ) + i ) + 1 ) (3 * n ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ (((2 * n ) + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * n ) + i )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ (((2 * i ) <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (out: Z)  (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_full out (3 * n ) )
|--
  EX (a: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (IdentityRange 0 a ) ”
  &&  (IntArray.seg out 0 0 a )
  **  (IntArray.undef_seg out 0 (3 * n ) )
) \/
(
forall (n: Z)  (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  TT && emp 
|--
  “ (IdentityRange 0 (@nil Z) ) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (IdentityRange 0 (@nil Z) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z)  (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((n % ( 2 ) ) = 1)
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (out: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) (3 * n ) )
|--
  EX (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (IdentityRange (i + 1 ) a_2 ) ”
  &&  (IntArray.seg out 0 (i + 1 ) a_2 )
  **  (IntArray.undef_seg out (i + 1 ) (3 * n ) )
) \/
(
forall (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  TT && emp 
|--
  “ (IdentityRange (i + 1 ) ((@app Z) (a) (((@cons Z) (i) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  (IdentityRange (i + 1 ) ((@app Z) (a) (((@cons Z) (i) ((@nil Z))))) )
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (out: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  (IntArray.seg out 0 i a )
  **  (IntArray.undef_seg out i (3 * n ) )
|--
  EX (a_2: (@list Z))  (b: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (IdentityRange n a_2 ) ”
  &&  “ (IdentityRange 0 b ) ”
  &&  (IntArray.seg out 0 n a_2 )
  **  (IntArray.seg out n (n + 0 ) b )
  **  (IntArray.undef_seg out (n + 0 ) (3 * n ) )
) \/
(
forall (n: Z) (out: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  (IntArray.seg out 0 i a )
|--
  EX (a_2: (@list Z))  (b: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (IdentityRange n a_2 ) ”
  &&  “ (IdentityRange 0 b ) ”
  &&  (IntArray.seg out 0 n a_2 )
  **  (IntArray.seg out n (n + 0 ) b )
).

Definition solver_entail_wit_4 :=
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  (IntArray.seg out n ((n + i ) + 1 ) ((@app Z) (b) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg out ((n + i ) + 1 ) (3 * n ) )
  **  (IntArray.seg out 0 n a )
|--
  EX (a_2: (@list Z))  (b_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (IdentityRange n a_2 ) ”
  &&  “ (IdentityRange (i + 1 ) b_2 ) ”
  &&  (IntArray.seg out 0 n a_2 )
  **  (IntArray.seg out n (n + (i + 1 ) ) b_2 )
  **  (IntArray.undef_seg out (n + (i + 1 ) ) (3 * n ) )
) \/
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  (IntArray.seg out n ((n + i ) + 1 ) ((@app Z) (b) (((@cons Z) (i) ((@nil Z))))) )
|--
  EX (b_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (IdentityRange n a ) ”
  &&  “ (IdentityRange (i + 1 ) b_2 ) ”
  &&  (IntArray.seg out n (n + (i + 1 ) ) b_2 )
).

Definition solver_entail_wit_5 :=
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (n + i ) b )
  **  (IntArray.undef_seg out (n + i ) (3 * n ) )
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (c: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (IdentityRange n a_2 ) ”
  &&  “ (IdentityRange n b_2 ) ”
  &&  “ (TwiceModRange n 0 c ) ”
  &&  (IntArray.seg out 0 n a_2 )
  **  (IntArray.seg out n (2 * n ) b_2 )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + 0 ) c )
  **  (IntArray.undef_seg out ((2 * n ) + 0 ) (3 * n ) )
) \/
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  (IntArray.seg out n (n + i ) b )
|--
  EX (b_2: (@list Z))  (c: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (IdentityRange n a ) ”
  &&  “ (IdentityRange n b_2 ) ”
  &&  “ (TwiceModRange n 0 c ) ”
  &&  (IntArray.seg out n (2 * n ) b_2 )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + 0 ) c )
).

Definition solver_entail_wit_6 :=
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  (IntArray.seg out (2 * n ) (((2 * n ) + i ) + 1 ) ((@app Z) (c) (((@cons Z) (((2 * i ) % ( n ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg out (((2 * n ) + i ) + 1 ) (3 * n ) )
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (c_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (IdentityRange n a_2 ) ”
  &&  “ (IdentityRange n b_2 ) ”
  &&  “ (TwiceModRange n (i + 1 ) c_2 ) ”
  &&  (IntArray.seg out 0 n a_2 )
  **  (IntArray.seg out n (2 * n ) b_2 )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + (i + 1 ) ) c_2 )
  **  (IntArray.undef_seg out ((2 * n ) + (i + 1 ) ) (3 * n ) )
) \/
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  (IntArray.seg out (2 * n ) (((2 * n ) + i ) + 1 ) ((@app Z) (c) (((@cons Z) (((2 * i ) % ( n ) )) ((@nil Z))))) )
|--
  EX (c_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (IdentityRange n a ) ”
  &&  “ (IdentityRange n b ) ”
  &&  “ (TwiceModRange n (i + 1 ) c_2 ) ”
  &&  (IntArray.seg out (2 * n ) ((2 * n ) + (i + 1 ) ) c_2 )
).

Definition solver_return_wit_1 :=
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (c_2: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (Spec n ((@Some (((@list Z) * (@list Z)) * (@list Z))) (((@pair ((@list Z) * (@list Z)) (@list Z)) (((@pair (@list Z) (@list Z)) (a_2) (b_2))) (c_2)))) ) ”
  &&  (IntArray.full out (3 * n ) ((@app Z) (a_2) (((@app Z) (b_2) (c_2)))) )
) \/
(
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (c_2: (@list Z)) ,
  “ (Spec n ((@Some (((@list Z) * (@list Z)) * (@list Z))) (((@pair ((@list Z) * (@list Z)) (@list Z)) (((@pair (@list Z) (@list Z)) (a_2) (b_2))) (c_2)))) ) ”
  &&  (IntArray.full out (3 * n ) ((@app Z) (a_2) (((@app Z) (b_2) (c_2)))) )
).

Definition solver_return_wit_2 :=
(
forall (n: Z) (out: Z)  (PreH1 : ((Z.land n 1) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (IntArray.undef_full out (3 * n ) )
|--
  “ (0 = 0) ”
  &&  “ (Spec n (@None (((@list Z) * (@list Z)) * (@list Z))) ) ”
  &&  (IntArray.undef_full out (3 * n ) )
) \/
(
forall (n: Z)  (PreH1 : ((Z.land n 1) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  TT && emp 
|--
  “ (Spec n (@None (((@list Z) * (@list Z)) * (@list Z))) ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (n: Z)  (PreH1 : ((Z.land n 1) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (Spec n (@None (((@list Z) * (@list Z)) * (@list Z))) )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (out: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a )),
  (IntArray.seg out 0 i a )
  **  (IntArray.undef_seg out i (3 * n ) )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (IdentityRange i a ) ”
  &&  (((out + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (i + 1 ) (3 * n ) )
  **  (IntArray.seg out 0 i a )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange i b )),
  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (n + i ) b )
  **  (IntArray.undef_seg out (n + i ) (3 * n ) )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (IdentityRange n a ) ”
  &&  “ (IdentityRange i b ) ”
  &&  (((out + ((n + i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out ((n + i ) + 1 ) (3 * n ) )
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (n + i ) b )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (out: Z) (a: (@list Z)) (b: (@list Z)) (c: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((n % ( 2 ) ) = 1)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a )) (PreH8 : (IdentityRange n b )) (PreH9 : (TwiceModRange n i c )),
  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
  **  (IntArray.undef_seg out ((2 * n ) + i ) (3 * n ) )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((n % ( 2 ) ) = 1) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (IdentityRange n a ) ”
  &&  “ (IdentityRange n b ) ”
  &&  “ (TwiceModRange n i c ) ”
  &&  (((out + (((2 * n ) + i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (((2 * n ) + i ) + 1 ) (3 * n ) )
  **  (IntArray.seg out 0 n a )
  **  (IntArray.seg out n (2 * n ) b )
  **  (IntArray.seg out (2 * n ) ((2 * n ) + i ) c )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
