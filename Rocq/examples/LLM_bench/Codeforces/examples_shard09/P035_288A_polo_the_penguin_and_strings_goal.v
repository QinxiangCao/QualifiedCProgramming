From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i8], i32)%ctype :=
  fun F =>
ALL (length: Z),
ALL (alphabet_size: Z),
HoareFun ([i32; i32;  * i8], i32)%ctype
  (fun '((_ as n), ((_ as k), (_ as out))) =>
  (“ (1 <= length) ”
  &&  “ (length <= 1000000) ”
  &&  “ (1 <= alphabet_size) ”
  &&  “ (alphabet_size <= 26) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  (CharArray.undef_full out (n + 1 ) )))
  (fun '((_ as n), ((_ as k), (_ as out))) retval =>
(orp
  (EX (out_spec: (@option (@list Z)))  (xs: (@list Z)) ,
  “ (Spec length alphabet_size out_spec ) ”
  &&  “ (P035ReturnBridge out_spec retval ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec = ((@Some (@list Z)) (xs))) ”
  &&  “ (retval = 1) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) (xs) (((@cons Z) (0) ((@nil Z))))) ))
  (EX (out_spec_2: (@option (@list Z))) ,
  “ (Spec length alphabet_size out_spec_2 ) ”
  &&  “ (P035ReturnBridge out_spec_2 retval ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec_2 = (@None (@list Z))) ”
  &&  “ (retval = 0) ”
  &&  (CharArray.undef_full out (n + 1 ) ))))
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
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <= n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (k <= n)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000)) (PreH5 : (1 <= alphabet_size)) (PreH6 : (alphabet_size <= 26)) (PreH7 : (n = length)) (PreH8 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (n <= 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <= n)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000)) (PreH5 : (1 <= alphabet_size)) (PreH6 : (alphabet_size <= 26)) (PreH7 : (n = length)) (PreH8 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <> 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_8 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_9 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_11 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
  **  (CharArray.undef_seg out 1 (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
  **  (CharArray.undef_seg out 1 (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((( &( "alt" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ ((n - (k - 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - (k - 2 ) )) ”
.

Definition solver_safety_wit_15 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((( &( "alt" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition solver_safety_wit_16 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((( &( "alt" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_17 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "alt" ) )) # Int  |-> (n - (k - 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (CharArray.full out (i + 1 ) ((@app Z) ((AlternatingPrefix (i))) (((@cons Z) ((signed_last_nbits ((97 + (i % ( 2 ) ) )) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (CharArray.full out (i + 1 ) ((@app Z) ((AlternatingPrefix (i))) (((@cons Z) ((signed_last_nbits ((97 + (i % ( 2 ) ) )) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((97 + (i % ( 2 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (97 + (i % ( 2 ) ) )) ”
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((97 + (i % ( 2 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (97 + (i % ( 2 ) ) )) ”
).

Definition solver_safety_wit_20_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((97 + (i % ( 2 ) ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_20_split_goal_2 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((INT_MIN) <= (97 + (i % ( 2 ) ) )) ”
.

Definition solver_safety_wit_21 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_22 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_23 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_24 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2 ) ))) (PreH9 : (2 <= alt)) (PreH10 : (alt <= n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (k - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ ((k - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 2 )) ”
.

Definition solver_safety_wit_26 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2 ) ))) (PreH9 : (2 <= alt)) (PreH10 : (alt <= n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (k - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_27 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) ((99 + i )) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((alt + i ) + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) ((99 + i )) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((alt + i ) + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ ((alt + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (alt + i )) ”
.

Definition solver_safety_wit_30 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ ((99 + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (99 + i )) ”
.

Definition solver_safety_wit_31 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ (99 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 99) ”
.

Definition solver_safety_wit_32 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_33 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z)  (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2 ) ))) (PreH9 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "alt" ) )) # Int  |-> alt)
  **  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (((out + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
|--
  “ (n = 1) ”
  &&  “ (k = 1) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) ) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (((out + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
|--
  “ (Spec length 1 ((@Some (@list Z)) ((PoloCandidate (length) (1)))) ) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (((out + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
|--
  “ (Spec length 1 ((@Some (@list Z)) ((PoloCandidate (length) (1)))) ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (((out + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
|--
  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_entail_wit_2 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  (CharArray.undef_full out (n + 1 ) )
|--
  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ ((n - (k - 2 ) ) = (n - (k - 2 ) )) ”
  &&  “ (2 <= (n - (k - 2 ) )) ”
  &&  “ ((n - (k - 2 ) ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - (k - 2 ) )) ”
  &&  (CharArray.full out 0 (AlternatingPrefix (0)) )
  **  (CharArray.undef_seg out 0 (n + 1 ) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  TT && emp 
|--
  “ ((AlternatingPrefix (0)) = (@nil Z)) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (k <> 1)) (PreH2 : (k <> 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  ((AlternatingPrefix (0)) = (@nil Z))
.

Definition solver_entail_wit_3 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (CharArray.full out (i + 1 ) ((@app Z) ((AlternatingPrefix (i))) (((@cons Z) ((signed_last_nbits ((97 + (i % ( 2 ) ) )) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
|--
  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ (alt = (n - (k - 2 ) )) ”
  &&  “ (2 <= alt) ”
  &&  “ (alt <= n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= alt) ”
  &&  (CharArray.full out (i + 1 ) (AlternatingPrefix ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  TT && emp 
|--
  “ (((@app Z) ((AlternatingPrefix (i))) (((@cons Z) ((signed_last_nbits ((97 + (i % ( 2 ) ) )) (8))) ((@nil Z))))) = (AlternatingPrefix ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (((@app Z) ((AlternatingPrefix (i))) (((@cons Z) ((signed_last_nbits ((97 + (i % ( 2 ) ) )) (8))) ((@nil Z))))) = (AlternatingPrefix ((i + 1 ))))
.

Definition solver_entail_wit_4 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ (alt = (n - (k - 2 ) )) ”
  &&  “ (2 <= alt) ”
  &&  “ (alt <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (k - 2 )) ”
  &&  (CharArray.full out (alt + 0 ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (0)))) )
  **  (CharArray.undef_seg out (alt + 0 ) (n + 1 ) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (CharArray.full out i (AlternatingPrefix (i)) )
|--
  (CharArray.full out (alt + 0 ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (0)))) )
).

Definition solver_entail_wit_4_split_goal_spatial :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (CharArray.full out i (AlternatingPrefix (i)) )
|--
  (CharArray.full out (alt + 0 ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (0)))) )
.

Definition solver_entail_wit_5 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) ((99 + i )) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((alt + i ) + 1 ) (n + 1 ) )
|--
  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ (alt = (n - (k - 2 ) )) ”
  &&  “ (2 <= alt) ”
  &&  “ (alt <= n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (k - 2 )) ”
  &&  (CharArray.full out (alt + (i + 1 ) ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail ((i + 1 ))))) )
  **  (CharArray.undef_seg out (alt + (i + 1 ) ) (n + 1 ) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) ((99 + i )) ((@nil Z))))) )
|--
  (CharArray.full out (alt + (i + 1 ) ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail ((i + 1 ))))) )
).

Definition solver_entail_wit_5_split_goal_spatial :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) ((99 + i )) ((@nil Z))))) )
|--
  (CharArray.full out (alt + (i + 1 ) ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail ((i + 1 ))))) )
.

Definition solver_entail_wit_6 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((alt + i ) + 1 ) (n + 1 ) )
|--
  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ (alt = (n - (k - 2 ) )) ”
  &&  “ (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) ) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (Spec length alphabet_size ((@Some (@list Z)) ((PoloCandidate (length) (alphabet_size)))) ) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (Spec length alphabet_size ((@Some (@list Z)) ((PoloCandidate (length) (alphabet_size)))) ) ”
.

Definition solver_entail_wit_6_split_goal_spatial :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out ((alt + i ) + 1 ) ((@app Z) (((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_return_wit_1 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z)  (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2 ) ))) (PreH9 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (out_spec: (@option (@list Z)))  (xs: (@list Z)) ,
  “ (Spec length alphabet_size out_spec ) ”
  &&  “ (P035ReturnBridge out_spec 1 ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec = ((@Some (@list Z)) (xs))) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) (xs) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (alt: Z)  (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2 ) ))) (PreH9 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  TT && emp 
|--
  “ (((@Zlength Z) ((PoloCandidate (length) (alphabet_size)))) = length) ”
  &&  “ (P035ReturnBridge ((@Some (@list Z)) ((PoloCandidate (length) (alphabet_size)))) 1 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (alt: Z)  (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2 ) ))) (PreH9 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  (((@Zlength Z) ((PoloCandidate (length) (alphabet_size)))) = length)
.

Definition solver_return_wit_1_split_goal_2 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (alt: Z)  (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2 ) ))) (PreH9 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  (P035ReturnBridge ((@Some (@list Z)) ((PoloCandidate (length) (alphabet_size)))) 1 )
.

Definition solver_return_wit_2 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  (CharArray.full out (n + 1 ) ((@app Z) ((PoloCandidate (n) (k))) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (out_spec: (@option (@list Z)))  (xs: (@list Z)) ,
  “ (Spec length alphabet_size out_spec ) ”
  &&  “ (P035ReturnBridge out_spec 1 ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec = ((@Some (@list Z)) (xs))) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) (xs) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  TT && emp 
|--
  “ (((@Zlength Z) ((PoloCandidate (1) (1)))) = 1) ”
  &&  “ (P035ReturnBridge ((@Some (@list Z)) ((PoloCandidate (1) (1)))) 1 ) ”
  &&  “ (Spec length alphabet_size ((@Some (@list Z)) ((PoloCandidate (1) (1)))) ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  (((@Zlength Z) ((PoloCandidate (1) (1)))) = 1)
.

Definition solver_return_wit_2_split_goal_2 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  (P035ReturnBridge ((@Some (@list Z)) ((PoloCandidate (1) (1)))) 1 )
.

Definition solver_return_wit_2_split_goal_3 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : (Spec n k ((@Some (@list Z)) ((PoloCandidate (n) (k)))) )),
  (Spec length alphabet_size ((@Some (@list Z)) ((PoloCandidate (1) (1)))) )
.

Definition solver_return_wit_3 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)),
  (CharArray.undef_full out (n + 1 ) )
|--
  EX (out_spec: (@option (@list Z))) ,
  “ (Spec length alphabet_size out_spec ) ”
  &&  “ (P035ReturnBridge out_spec 0 ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec = (@None (@list Z))) ”
  &&  “ (0 = 0) ”
  &&  (CharArray.undef_full out (n + 1 ) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)),
  TT && emp 
|--
  “ (P035ReturnBridge (@None (@list Z)) 0 ) ”
  &&  “ (Spec length alphabet_size (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)),
  (P035ReturnBridge (@None (@list Z)) 0 )
.

Definition solver_return_wit_3_split_goal_2 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)),
  (Spec length alphabet_size (@None (@list Z)) )
.

Definition solver_return_wit_4 :=
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  (CharArray.undef_full out (n + 1 ) )
|--
  EX (out_spec: (@option (@list Z))) ,
  “ (Spec length alphabet_size out_spec ) ”
  &&  “ (P035ReturnBridge out_spec 0 ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec = (@None (@list Z))) ”
  &&  “ (0 = 0) ”
  &&  (CharArray.undef_full out (n + 1 ) )
) \/
(
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  TT && emp 
|--
  “ (P035ReturnBridge (@None (@list Z)) 0 ) ”
  &&  “ (Spec length alphabet_size (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_4_split_goal_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  (P035ReturnBridge (@None (@list Z)) 0 )
.

Definition solver_return_wit_4_split_goal_2 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z)  (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)),
  (Spec length alphabet_size (@None (@list Z)) )
.

Definition solver_partial_solve_wit_1 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (CharArray.undef_full out (n + 1 ) )
|--
  “ (k = 1) ”
  &&  “ (n <= 1) ”
  &&  “ (k = 1) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000) ”
  &&  “ (1 <= alphabet_size) ”
  &&  “ (alphabet_size <= 26) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  (((out + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out 1 (n + 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z)  (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)),
  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
  **  (CharArray.undef_seg out 1 (n + 1 ) )
|--
  “ (k = 1) ”
  &&  “ (n <= 1) ”
  &&  “ (k = 1) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000) ”
  &&  “ (1 <= alphabet_size) ”
  &&  “ (alphabet_size <= 26) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  (((out + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (((out + (0 * sizeof(CHAR)))) # Char  |-> 97)
.

Definition solver_partial_solve_wit_3 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= alt)),
  (CharArray.full out i (AlternatingPrefix (i)) )
  **  (CharArray.undef_seg out i (n + 1 ) )
|--
  “ (i < alt) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ (alt = (n - (k - 2 ) )) ”
  &&  “ (2 <= alt) ”
  &&  “ (alt <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= alt) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (i + 1 ) (n + 1 ) )
  **  (CharArray.full out i (AlternatingPrefix (i)) )
.

Definition solver_partial_solve_wit_4 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i < (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ (i < (k - 2 )) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ (alt = (n - (k - 2 ) )) ”
  &&  “ (2 <= alt) ”
  &&  “ (alt <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (k - 2 )) ”
  &&  (((out + ((alt + i ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out ((alt + i ) + 1 ) (n + 1 ) )
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
.

Definition solver_partial_solve_wit_5 :=
forall (length: Z) (alphabet_size: Z) (n: Z) (k: Z) (out: Z) (alt: Z) (i: Z)  (PreH1 : (i >= (k - 2 ))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2 ) ))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : (0 <= i)) (PreH13 : (i <= (k - 2 ))),
  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
  **  (CharArray.undef_seg out (alt + i ) (n + 1 ) )
|--
  “ (i >= (k - 2 )) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 26) ”
  &&  “ (k <= n) ”
  &&  “ (alt = (n - (k - 2 ) )) ”
  &&  “ (2 <= alt) ”
  &&  “ (alt <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (k - 2 )) ”
  &&  (((out + (n * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out n (alt + i ) (n + 1 ) )
  **  (CharArray.full out (alt + i ) ((@app Z) ((AlternatingPrefix (alt))) ((IncreasingTail (i)))) )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.

End VC_Correct.
