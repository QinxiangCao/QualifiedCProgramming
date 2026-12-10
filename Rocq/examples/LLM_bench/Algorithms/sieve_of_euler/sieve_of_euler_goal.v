From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sieve_of_euler.sieve_of_euler_lib.
Local Open Scope sac.

Module Specs.
Module get_prime.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (prime0: (@list Z)),
HoareFun ([i32; i32;  * i32],  * i32)%ctype
  (fun '((_ as n), ((_ as tot), (_ as prime))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime0 )))
  (fun '((_ as n), ((_ as tot), (_ as prime))) retval =>
  (EX (prime_out: (@list Z))  (final_tot: Z) ,
  “ (retval = prime) ”
  &&  “ (0 <= final_tot) ”
  &&  “ (final_tot <= n) ”
  &&  “ (Modern.PrimePrefixList n final_tot prime_out ) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime_out )))
  F.
End get_prime.
End Specs.

Module FnPtrSpec.
Module get_prime.
Definition default : Assertion :=
  func_ptr_spec ( &( "get_prime" ) ) Specs.get_prime.default.
End get_prime.
End FnPtrSpec.

(*----- Function get_prime -----*)

Definition get_prime_safety_wit_1 :=
forall (prime0: (@list Z)) (n: Z) (tot: Z) (prime: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Z) (prime0)) = n)),
  ((( &( "z" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "flag" ) ) 46341 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_prime_safety_wit_2 :=
forall (prime0: (@list Z)) (n: Z) (tot: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 z flag_init )
  **  (IntArray.undef_seg ( &( "flag" ) ) z (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_prime_safety_wit_3 :=
forall (prime0: (@list Z)) (n: Z) (tot: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  (IntArray.seg ( &( "flag" ) ) 2 (z + 1 ) ((@app Z) (flag_init) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (z + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ ((z + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z + 1 )) ”
.

Definition get_prime_safety_wit_4 :=
forall (prime0: (@list Z)) (n: Z) (tot: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  (IntArray.seg ( &( "flag" ) ) 2 (z + 1 ) ((@app Z) (flag_init) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (z + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_safety_wit_5 :=
forall (prime0: (@list Z)) (n: Z) (tot: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 z flag_init )
  **  (IntArray.undef_seg ( &( "flag" ) ) z (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_prime_safety_wit_6 :=
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> 0)
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 z flag_init )
  **  (IntArray.undef_seg ( &( "flag" ) ) z (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_prime_safety_wit_7 :=
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) ((@replace_Znth Z) ((i - 2 )) (i) (flag_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_prime_safety_wit_8 :=
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) ((@replace_Znth Z) ((i - 2 )) (i) (flag_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_safety_wit_9 :=
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_prime_safety_wit_10 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ ((tot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tot + 1 )) ”
.

Definition get_prime_safety_wit_11 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_safety_wit_12 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg prime 1 (n + 1 ) ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> (tot + 1 ))
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_safety_wit_13 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_safety_wit_14 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (EulerInnerState n i j tot flag_l prime_l )) (PreH10 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH11 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ ((i * (Znth (j - 1 ) prime_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * (Znth (j - 1 ) prime_l 0) )) ”
.

Definition get_prime_safety_wit_15 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j > tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ False ”
.

Definition get_prime_safety_wit_16 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ ((i * (Znth (j - 1 ) prime_l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * (Znth (j - 1 ) prime_l 0) )) ”
.

Definition get_prime_safety_wit_17 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH10 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))) (PreH16 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 1 ) prime_l 0) <> (-1))) ”
  &&  “ ((Znth (j - 1 ) prime_l 0) <> 0) ”
.

Definition get_prime_safety_wit_18 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH10 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))) (PreH16 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_prime_safety_wit_19 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1 ))) (PreH8 : ((j + 1 ) <= tot)) (PreH9 : (EulerInnerState n i (j + 1 ) tot flag_l prime_l )) (PreH10 : (2 <= (Znth j prime_l 0))) (PreH11 : ((Znth j prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition get_prime_safety_wit_20 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1 ))) (PreH8 : ((j + 1 ) <= tot)) (PreH9 : (EulerInnerState n i (j + 1 ) tot flag_l prime_l )) (PreH10 : (2 <= (Znth j prime_l 0))) (PreH11 : ((Znth j prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_safety_wit_21 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i * (Znth (j - 1 ) prime_l 0) ) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_prime_safety_wit_22 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i * (Znth (j - 1 ) prime_l 0) ) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_safety_wit_23 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH10 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH11 : (EulerOuterState n (i + 1 ) tot flag_l prime_l )) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (2 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= (n + 1 ))) (PreH16 : (0 <= tot)) (PreH17 : (tot < (i + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_prime_safety_wit_24 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH10 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH11 : (EulerOuterState n (i + 1 ) tot flag_l prime_l )) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (2 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= (n + 1 ))) (PreH16 : (0 <= tot)) (PreH17 : (tot < (i + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "prime" ) )) # Ptr  |-> prime)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tot" ) )) # Int  |-> tot)
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_prime_entail_wit_1 :=
(
forall (prime0: (@list Z)) (n: Z) (prime: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.undef_full ( &( "flag" ) ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  EX (flag_init: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (flag_init)) = (2 - 2 )) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 2 flag_init )
  **  (IntArray.undef_seg ( &( "flag" ) ) 2 (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
) \/
(
forall (prime0: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.undef_full ( &( "flag" ) ) 46341 )
|--
  “ (((@Zlength Z) ((@nil Z))) = (2 - 2 )) ”
  &&  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 2 (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
).

Definition get_prime_entail_wit_1_split_goal_1 :=
forall (prime0: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.undef_full ( &( "flag" ) ) 46341 )
|--
  “ (((@Zlength Z) ((@nil Z))) = (2 - 2 )) ”
.

Definition get_prime_entail_wit_1_split_goal_spatial :=
forall (prime0: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.undef_full ( &( "flag" ) ) 46341 )
|--
  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 2 (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Definition get_prime_entail_wit_2 :=
(
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  (IntArray.seg ( &( "flag" ) ) 2 (z + 1 ) ((@app Z) (flag_init) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (z + 1 ) (n + 1 ) )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_init_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  “ (2 <= (z + 1 )) ”
  &&  “ ((z + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (flag_init_2)) = ((z + 1 ) - 2 )) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 (z + 1 ) flag_init_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (z + 1 ) (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
) \/
(
forall (prime0: (@list Z)) (n: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  TT && emp 
|--
  “ (((@Zlength Z) (((@app Z) (flag_init) (((@cons Z) (0) ((@nil Z))))))) = ((z + 1 ) - 2 )) ”
  &&  emp
).

Definition get_prime_entail_wit_2_split_goal_1 :=
forall (prime0: (@list Z)) (n: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  (((@Zlength Z) (((@app Z) (flag_init) (((@cons Z) (0) ((@nil Z))))))) = ((z + 1 ) - 2 ))
.

Definition get_prime_entail_wit_3 :=
(
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 z flag_init )
  **  (IntArray.undef_seg ( &( "flag" ) ) z (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_l: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (EulerInitPrefix n 2 flag_l ) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
) \/
(
forall (prime0: (@list Z)) (n: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  (IntArray.seg ( &( "flag" ) ) 2 z flag_init )
|--
  EX (flag_l: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (EulerInitPrefix n 2 flag_l ) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
).

Definition get_prime_entail_wit_4 :=
(
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) ((@replace_Znth Z) ((i - 2 )) (i) (flag_l)) )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  EX (flag_l_2: (@list Z)) ,
  “ (tot = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (EulerInitPrefix n (i + 1 ) flag_l_2 ) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
) \/
(
forall (prime0: (@list Z)) (n: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  TT && emp 
|--
  “ (((@Zlength Z) (((@replace_Znth Z) ((i - 2 )) (i) (flag_l)))) = (n - 1 )) ”
  &&  “ (EulerInitPrefix n (i + 1 ) ((@replace_Znth Z) ((i - 2 )) (i) (flag_l)) ) ”
  &&  emp
).

Definition get_prime_entail_wit_4_split_goal_1 :=
forall (prime0: (@list Z)) (n: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (((@Zlength Z) (((@replace_Znth Z) ((i - 2 )) (i) (flag_l)))) = (n - 1 ))
.

Definition get_prime_entail_wit_4_split_goal_2 :=
forall (prime0: (@list Z)) (n: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (EulerInitPrefix n (i + 1 ) ((@replace_Znth Z) ((i - 2 )) (i) (flag_l)) )
.

Definition get_prime_entail_wit_5 :=
(
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  EX (flag_l_2: (@list Z))  (prime_l: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (0 <= tot) ”
  &&  “ (tot < 2) ”
  &&  “ (EulerOuterState n 2 tot flag_l_2 prime_l ) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
) \/
(
forall (prime0: (@list Z)) (n: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  TT && emp 
|--
  “ (EulerOuterState n 2 0 flag_l prime0 ) ”
  &&  emp
).

Definition get_prime_entail_wit_5_split_goal_1 :=
forall (prime0: (@list Z)) (n: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i > n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (EulerOuterState n 2 0 flag_l prime0 )
.

Definition get_prime_entail_wit_6_1 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg prime 1 (n + 1 ) ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= (tot + 1 )) ”
  &&  “ ((tot + 1 ) <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (tot + 1 )) ”
  &&  “ (EulerInnerState n i 1 (tot + 1 ) flag_l_2 prime_l_2 ) ”
  &&  “ (2 <= (Znth (1 - 1 ) prime_l_2 0)) ”
  &&  “ ((Znth (1 - 1 ) prime_l_2 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  “ ((tot + 1 ) < (i + 1 )) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  TT && emp 
|--
  “ (((@Zlength Z) (((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)))) = n) ”
  &&  “ ((Znth (1 - 1 ) ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) 0) <= i) ”
  &&  “ (2 <= (Znth (1 - 1 ) ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) 0)) ”
  &&  “ (EulerInnerState n i 1 (tot + 1 ) flag_l ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) ) ”
  &&  emp
).

Definition get_prime_entail_wit_6_1_split_goal_1 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (((@Zlength Z) (((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)))) = n)
.

Definition get_prime_entail_wit_6_1_split_goal_2 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  ((Znth (1 - 1 ) ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) 0) <= i)
.

Definition get_prime_entail_wit_6_1_split_goal_3 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (2 <= (Znth (1 - 1 ) ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) 0))
.

Definition get_prime_entail_wit_6_1_split_goal_4 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (EulerInnerState n i 1 (tot + 1 ) flag_l ((@replace_Znth Z) (((tot + 1 ) - 1 )) (i) (prime_l)) )
.

Definition get_prime_entail_wit_6_2 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= tot) ”
  &&  “ (EulerInnerState n i 1 tot flag_l_2 prime_l_2 ) ”
  &&  “ (2 <= (Znth (1 - 1 ) prime_l_2 0)) ”
  &&  “ ((Znth (1 - 1 ) prime_l_2 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  TT && emp 
|--
  “ ((Znth (1 - 1 ) prime_l 0) <= i) ”
  &&  “ (2 <= (Znth (1 - 1 ) prime_l 0)) ”
  &&  “ (EulerInnerState n i 1 tot flag_l prime_l ) ”
  &&  “ (1 <= tot) ”
  &&  “ (1 <= tot) ”
  &&  emp
).

Definition get_prime_entail_wit_6_2_split_goal_1 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  ((Znth (1 - 1 ) prime_l 0) <= i)
.

Definition get_prime_entail_wit_6_2_split_goal_2 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (2 <= (Znth (1 - 1 ) prime_l 0))
.

Definition get_prime_entail_wit_6_2_split_goal_3 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (EulerInnerState n i 1 tot flag_l prime_l )
.

Definition get_prime_entail_wit_6_2_split_goal_4 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (1 <= tot)
.

Definition get_prime_entail_wit_6_2_split_goal_5 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) <> i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (1 <= tot)
.

Definition get_prime_entail_wit_7 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) ((@replace_Znth Z) (((i * (Znth (j - 1 ) prime_l 0) ) - 2 )) ((Znth (j - 1 ) prime_l 0)) (flag_l)) )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= tot) ”
  &&  “ ((i * (Znth (j - 1 ) prime_l_2 0) ) <= n) ”
  &&  “ (EulerInnerMarkedState n i j tot flag_l_2 prime_l_2 ) ”
  &&  “ (2 <= (Znth (j - 1 ) prime_l_2 0)) ”
  &&  “ ((Znth (j - 1 ) prime_l_2 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  “ (~((Z.divide (Znth (j - 1 ) prime_l_2 0) i )) -> ((j + 1 ) <= tot)) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  TT && emp 
|--
  “ (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot)) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((i * (Znth (j - 1 ) prime_l 0) ) - 2 )) ((Znth (j - 1 ) prime_l 0)) (flag_l)))) = (n - 1 )) ”
  &&  “ (EulerInnerMarkedState n i j tot ((@replace_Znth Z) (((i * (Znth (j - 1 ) prime_l 0) ) - 2 )) ((Znth (j - 1 ) prime_l 0)) (flag_l)) prime_l ) ”
  &&  emp
).

Definition get_prime_entail_wit_7_split_goal_1 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))
.

Definition get_prime_entail_wit_7_split_goal_2 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (((@Zlength Z) (((@replace_Znth Z) (((i * (Znth (j - 1 ) prime_l 0) ) - 2 )) ((Znth (j - 1 ) prime_l 0)) (flag_l)))) = (n - 1 ))
.

Definition get_prime_entail_wit_7_split_goal_3 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (EulerInnerMarkedState n i j tot ((@replace_Znth Z) (((i * (Znth (j - 1 ) prime_l 0) ) - 2 )) ((Znth (j - 1 ) prime_l 0)) (flag_l)) prime_l )
.

Definition get_prime_entail_wit_8 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= tot) ”
  &&  “ (2 <= (Znth (j - 1 ) prime_l_2 0)) ”
  &&  “ ((Znth (j - 1 ) prime_l_2 0) <= i) ”
  &&  “ (EulerOuterState n (i + 1 ) tot flag_l_2 prime_l_2 ) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= tot) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  TT && emp 
|--
  “ (EulerOuterState n (i + 1 ) tot flag_l prime_l ) ”
  &&  emp
).

Definition get_prime_entail_wit_8_split_goal_1 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) = 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (EulerOuterState n (i + 1 ) tot flag_l prime_l )
.

Definition get_prime_entail_wit_9 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= tot) ”
  &&  “ (EulerInnerState n i (j + 1 ) tot flag_l_2 prime_l_2 ) ”
  &&  “ (2 <= (Znth j prime_l_2 0)) ”
  &&  “ ((Znth j prime_l_2 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  TT && emp 
|--
  “ ((Znth j prime_l 0) <= i) ”
  &&  “ (2 <= (Znth j prime_l 0)) ”
  &&  “ (EulerInnerState n i (j + 1 ) tot flag_l prime_l ) ”
  &&  “ ((j + 1 ) <= tot) ”
  &&  emp
).

Definition get_prime_entail_wit_9_split_goal_1 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  ((Znth j prime_l 0) <= i)
.

Definition get_prime_entail_wit_9_split_goal_2 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (2 <= (Znth j prime_l 0))
.

Definition get_prime_entail_wit_9_split_goal_3 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (EulerInnerState n i (j + 1 ) tot flag_l prime_l )
.

Definition get_prime_entail_wit_9_split_goal_4 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i % ( (Znth (j - 1 ) prime_l 0) ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))) (PreH17 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  ((j + 1 ) <= tot)
.

Definition get_prime_entail_wit_10 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1 ))) (PreH8 : ((j + 1 ) <= tot)) (PreH9 : (EulerInnerState n i (j + 1 ) tot flag_l prime_l )) (PreH10 : (2 <= (Znth j prime_l 0))) (PreH11 : ((Znth j prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= tot) ”
  &&  “ (EulerInnerState n i (j + 1 ) tot flag_l_2 prime_l_2 ) ”
  &&  “ (2 <= (Znth ((j + 1 ) - 1 ) prime_l_2 0)) ”
  &&  “ ((Znth ((j + 1 ) - 1 ) prime_l_2 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1 ))) (PreH8 : ((j + 1 ) <= tot)) (PreH9 : (EulerInnerState n i (j + 1 ) tot flag_l prime_l )) (PreH10 : (2 <= (Znth j prime_l 0))) (PreH11 : ((Znth j prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  TT && emp 
|--
  “ ((Znth ((j + 1 ) - 1 ) prime_l 0) <= i) ”
  &&  “ (2 <= (Znth ((j + 1 ) - 1 ) prime_l 0)) ”
  &&  emp
).

Definition get_prime_entail_wit_10_split_goal_1 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1 ))) (PreH8 : ((j + 1 ) <= tot)) (PreH9 : (EulerInnerState n i (j + 1 ) tot flag_l prime_l )) (PreH10 : (2 <= (Znth j prime_l 0))) (PreH11 : ((Znth j prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  ((Znth ((j + 1 ) - 1 ) prime_l 0) <= i)
.

Definition get_prime_entail_wit_10_split_goal_2 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1 ))) (PreH8 : ((j + 1 ) <= tot)) (PreH9 : (EulerInnerState n i (j + 1 ) tot flag_l prime_l )) (PreH10 : (2 <= (Znth j prime_l 0))) (PreH11 : ((Znth j prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  (2 <= (Znth ((j + 1 ) - 1 ) prime_l 0))
.

Definition get_prime_entail_wit_11_1 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i * (Znth (j - 1 ) prime_l 0) ) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= tot) ”
  &&  “ (tot < (i + 1 )) ”
  &&  “ (EulerOuterState n (i + 1 ) tot flag_l_2 prime_l_2 ) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i * (Znth (j - 1 ) prime_l 0) ) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))),
  TT && emp 
|--
  “ (EulerOuterState n (i + 1 ) tot flag_l prime_l ) ”
  &&  emp
).

Definition get_prime_entail_wit_11_1_split_goal_1 :=
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : ((i * (Znth (j - 1 ) prime_l 0) ) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))),
  (EulerOuterState n (i + 1 ) tot flag_l prime_l )
.

Definition get_prime_entail_wit_11_2 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH10 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH11 : (EulerOuterState n (i + 1 ) tot flag_l prime_l )) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (2 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= (n + 1 ))) (PreH16 : (0 <= tot)) (PreH17 : (tot < (i + 1 ))),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  EX (flag_l_2: (@list Z))  (prime_l_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= tot) ”
  &&  “ (tot < (i + 1 )) ”
  &&  “ (EulerOuterState n (i + 1 ) tot flag_l_2 prime_l_2 ) ”
  &&  “ (((@Zlength Z) (flag_l_2)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l_2)) = n) ”
  &&  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l_2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l_2 )
.

Definition get_prime_entail_wit_12 :=
(
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (0 <= tot)) (PreH7 : (tot < i)) (PreH8 : (EulerOuterState n i tot flag_l prime_l )) (PreH9 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  EX (flag_out: (@list Z))  (prime_out: (@list Z)) ,
  “ (0 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (EulerSieveResult n tot flag_out prime_out ) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime_out )
  **  (IntArray.undef_full ( &( "flag" ) ) 46341 )
) \/
(
forall (n: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (0 <= tot)) (PreH7 : (tot < i)) (PreH8 : (EulerOuterState n i tot flag_l prime_l )) (PreH9 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  EX (flag_out: (@list Z)) ,
  “ (0 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (EulerSieveResult n tot flag_out prime_l ) ”
  &&  (IntArray.undef_full ( &( "flag" ) ) 46341 )
).

Definition get_prime_return_wit_1 :=
(
forall (n: Z) (prime: Z) (flag_out: (@list Z)) (prime_out: (@list Z)) (tot: Z)  (PreH1 : (0 <= tot)) (PreH2 : (tot <= n)) (PreH3 : (EulerSieveResult n tot flag_out prime_out )),
  (IntArray.seg prime 1 (n + 1 ) prime_out )
|--
  EX (prime_out_2: (@list Z))  (final_tot: Z) ,
  “ (prime = prime) ”
  &&  “ (0 <= final_tot) ”
  &&  “ (final_tot <= n) ”
  &&  “ (Modern.PrimePrefixList n final_tot prime_out_2 ) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime_out_2 )
) \/
(
forall (n: Z) (flag_out: (@list Z)) (prime_out: (@list Z)) (tot: Z)  (PreH1 : (0 <= tot)) (PreH2 : (tot <= n)) (PreH3 : (EulerSieveResult n tot flag_out prime_out )),
  TT && emp 
|--
  EX (final_tot: Z) ,
  “ (0 <= final_tot) ”
  &&  “ (final_tot <= n) ”
  &&  “ (Modern.PrimePrefixList n final_tot prime_out ) ”
  &&  emp
).

Definition get_prime_partial_solve_wit_1 :=
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_init: (@list Z)) (z: Z)  (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Z) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1 ))) (PreH7 : (((@Zlength Z) (flag_init)) = (z - 2 ))),
  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 z flag_init )
  **  (IntArray.undef_seg ( &( "flag" ) ) z (n + 1 ) )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (z <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  “ (2 <= z) ”
  &&  “ (z <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (flag_init)) = (z - 2 )) ”
  &&  (((( &( "flag" ) ) + (z * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "flag" ) ) (z + 1 ) (n + 1 ) )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.seg ( &( "flag" ) ) 2 z flag_init )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Definition get_prime_partial_solve_wit_2 :=
forall (prime0: (@list Z)) (n: Z) (prime: Z) (flag_l: (@list Z)) (tot: Z) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (tot = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (EulerInitPrefix n i flag_l )) (PreH8 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH9 : (((@Zlength Z) (prime0)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
|--
  “ (i <= n) ”
  &&  “ (tot = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (EulerInitPrefix n i flag_l ) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  (((( &( "flag" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "flag" ) ) i 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime0 )
.

Definition get_prime_partial_solve_wit_3 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (0 <= tot)) (PreH7 : (tot < i)) (PreH8 : (EulerOuterState n i tot flag_l prime_l )) (PreH9 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH10 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= tot) ”
  &&  “ (tot < i) ”
  &&  “ (EulerOuterState n i tot flag_l prime_l ) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  (((( &( "flag" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 2 ) flag_l 0))
  **  (IntArray.missing_i ( &( "flag" ) ) i 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
.

Definition get_prime_partial_solve_wit_4 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z)  (PreH1 : ((Znth (i - 2 ) flag_l 0) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (0 <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l )) (PreH10 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH11 : (((@Zlength Z) (prime_l)) = n)),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ ((Znth (i - 2 ) flag_l 0) = i) ”
  &&  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= tot) ”
  &&  “ (tot < i) ”
  &&  “ (EulerOuterState n i tot flag_l prime_l ) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  (((prime + ((tot + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prime (tot + 1 ) 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Definition get_prime_partial_solve_wit_5 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (EulerInnerState n i j tot flag_l prime_l )) (PreH10 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH11 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH12 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH13 : (((@Zlength Z) (prime_l)) = n)) (PreH14 : (tot < (i + 1 ))),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= tot) ”
  &&  “ (EulerInnerState n i j tot flag_l prime_l ) ”
  &&  “ (2 <= (Znth (j - 1 ) prime_l 0)) ”
  &&  “ ((Znth (j - 1 ) prime_l 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (((prime + (j * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) prime_l 0))
  **  (IntArray.missing_i prime j 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Definition get_prime_partial_solve_wit_6 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (j <= tot) ”
  &&  “ ((i * (Znth (j - 1 ) prime_l 0) ) <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= tot) ”
  &&  “ (EulerInnerState n i j tot flag_l prime_l ) ”
  &&  “ (2 <= (Znth (j - 1 ) prime_l 0)) ”
  &&  “ ((Znth (j - 1 ) prime_l 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (((prime + (j * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) prime_l 0))
  **  (IntArray.missing_i prime j 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Definition get_prime_partial_solve_wit_7 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (j <= tot) ”
  &&  “ ((i * (Znth (j - 1 ) prime_l 0) ) <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= tot) ”
  &&  “ (EulerInnerState n i j tot flag_l prime_l ) ”
  &&  “ (2 <= (Znth (j - 1 ) prime_l 0)) ”
  &&  “ ((Znth (j - 1 ) prime_l 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (((prime + (j * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) prime_l 0))
  **  (IntArray.missing_i prime j 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Definition get_prime_partial_solve_wit_8 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l )) (PreH12 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH13 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH14 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH15 : (((@Zlength Z) (prime_l)) = n)) (PreH16 : (tot < (i + 1 ))),
  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
|--
  “ (j <= tot) ”
  &&  “ ((i * (Znth (j - 1 ) prime_l 0) ) <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= tot) ”
  &&  “ (EulerInnerState n i j tot flag_l prime_l ) ”
  &&  “ (2 <= (Znth (j - 1 ) prime_l 0)) ”
  &&  “ ((Znth (j - 1 ) prime_l 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  (((( &( "flag" ) ) + ((i * (Znth (j - 1 ) prime_l 0) ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "flag" ) ) (i * (Znth (j - 1 ) prime_l 0) ) 2 (n + 1 ) flag_l )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Definition get_prime_partial_solve_wit_9 :=
forall (n: Z) (prime: Z) (flag_l: (@list Z)) (prime_l: (@list Z)) (i: Z) (tot: Z) (j: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : ((i * (Znth (j - 1 ) prime_l 0) ) <= n)) (PreH10 : (EulerInnerMarkedState n i j tot flag_l prime_l )) (PreH11 : (2 <= (Znth (j - 1 ) prime_l 0))) (PreH12 : ((Znth (j - 1 ) prime_l 0) <= i)) (PreH13 : (((@Zlength Z) (flag_l)) = (n - 1 ))) (PreH14 : (((@Zlength Z) (prime_l)) = n)) (PreH15 : (tot < (i + 1 ))) (PreH16 : (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot))),
  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
  **  (IntArray.seg prime 1 (n + 1 ) prime_l )
|--
  “ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= tot) ”
  &&  “ (tot <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= tot) ”
  &&  “ ((i * (Znth (j - 1 ) prime_l 0) ) <= n) ”
  &&  “ (EulerInnerMarkedState n i j tot flag_l prime_l ) ”
  &&  “ (2 <= (Znth (j - 1 ) prime_l 0)) ”
  &&  “ ((Znth (j - 1 ) prime_l 0) <= i) ”
  &&  “ (((@Zlength Z) (flag_l)) = (n - 1 )) ”
  &&  “ (((@Zlength Z) (prime_l)) = n) ”
  &&  “ (tot < (i + 1 )) ”
  &&  “ (~((Z.divide (Znth (j - 1 ) prime_l 0) i )) -> ((j + 1 ) <= tot)) ”
  &&  (((prime + (j * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) prime_l 0))
  **  (IntArray.missing_i prime j 1 (n + 1 ) prime_l )
  **  (IntArray.seg ( &( "flag" ) ) 2 (n + 1 ) flag_l )
  **  (IntArray.undef_seg ( &( "flag" ) ) 0 2 )
  **  (IntArray.undef_seg ( &( "flag" ) ) (n + 1 ) 46341 )
.

Module Type VC_Correct.


Axiom proof_of_get_prime_safety_wit_1 : get_prime_safety_wit_1.
Axiom proof_of_get_prime_safety_wit_2 : get_prime_safety_wit_2.
Axiom proof_of_get_prime_safety_wit_3 : get_prime_safety_wit_3.
Axiom proof_of_get_prime_safety_wit_4 : get_prime_safety_wit_4.
Axiom proof_of_get_prime_safety_wit_5 : get_prime_safety_wit_5.
Axiom proof_of_get_prime_safety_wit_6 : get_prime_safety_wit_6.
Axiom proof_of_get_prime_safety_wit_7 : get_prime_safety_wit_7.
Axiom proof_of_get_prime_safety_wit_8 : get_prime_safety_wit_8.
Axiom proof_of_get_prime_safety_wit_9 : get_prime_safety_wit_9.
Axiom proof_of_get_prime_safety_wit_10 : get_prime_safety_wit_10.
Axiom proof_of_get_prime_safety_wit_11 : get_prime_safety_wit_11.
Axiom proof_of_get_prime_safety_wit_12 : get_prime_safety_wit_12.
Axiom proof_of_get_prime_safety_wit_13 : get_prime_safety_wit_13.
Axiom proof_of_get_prime_safety_wit_14 : get_prime_safety_wit_14.
Axiom proof_of_get_prime_safety_wit_15 : get_prime_safety_wit_15.
Axiom proof_of_get_prime_safety_wit_16 : get_prime_safety_wit_16.
Axiom proof_of_get_prime_safety_wit_17 : get_prime_safety_wit_17.
Axiom proof_of_get_prime_safety_wit_18 : get_prime_safety_wit_18.
Axiom proof_of_get_prime_safety_wit_19 : get_prime_safety_wit_19.
Axiom proof_of_get_prime_safety_wit_20 : get_prime_safety_wit_20.
Axiom proof_of_get_prime_safety_wit_21 : get_prime_safety_wit_21.
Axiom proof_of_get_prime_safety_wit_22 : get_prime_safety_wit_22.
Axiom proof_of_get_prime_safety_wit_23 : get_prime_safety_wit_23.
Axiom proof_of_get_prime_safety_wit_24 : get_prime_safety_wit_24.
Axiom proof_of_get_prime_entail_wit_1 : get_prime_entail_wit_1.
Axiom proof_of_get_prime_entail_wit_2 : get_prime_entail_wit_2.
Axiom proof_of_get_prime_entail_wit_3 : get_prime_entail_wit_3.
Axiom proof_of_get_prime_entail_wit_4 : get_prime_entail_wit_4.
Axiom proof_of_get_prime_entail_wit_5 : get_prime_entail_wit_5.
Axiom proof_of_get_prime_entail_wit_6_1 : get_prime_entail_wit_6_1.
Axiom proof_of_get_prime_entail_wit_6_2 : get_prime_entail_wit_6_2.
Axiom proof_of_get_prime_entail_wit_7 : get_prime_entail_wit_7.
Axiom proof_of_get_prime_entail_wit_8 : get_prime_entail_wit_8.
Axiom proof_of_get_prime_entail_wit_9 : get_prime_entail_wit_9.
Axiom proof_of_get_prime_entail_wit_10 : get_prime_entail_wit_10.
Axiom proof_of_get_prime_entail_wit_11_1 : get_prime_entail_wit_11_1.
Axiom proof_of_get_prime_entail_wit_11_2 : get_prime_entail_wit_11_2.
Axiom proof_of_get_prime_entail_wit_12 : get_prime_entail_wit_12.
Axiom proof_of_get_prime_return_wit_1 : get_prime_return_wit_1.
Axiom proof_of_get_prime_partial_solve_wit_1 : get_prime_partial_solve_wit_1.
Axiom proof_of_get_prime_partial_solve_wit_2 : get_prime_partial_solve_wit_2.
Axiom proof_of_get_prime_partial_solve_wit_3 : get_prime_partial_solve_wit_3.
Axiom proof_of_get_prime_partial_solve_wit_4 : get_prime_partial_solve_wit_4.
Axiom proof_of_get_prime_partial_solve_wit_5 : get_prime_partial_solve_wit_5.
Axiom proof_of_get_prime_partial_solve_wit_6 : get_prime_partial_solve_wit_6.
Axiom proof_of_get_prime_partial_solve_wit_7 : get_prime_partial_solve_wit_7.
Axiom proof_of_get_prime_partial_solve_wit_8 : get_prime_partial_solve_wit_8.
Axiom proof_of_get_prime_partial_solve_wit_9 : get_prime_partial_solve_wit_9.

End VC_Correct.
