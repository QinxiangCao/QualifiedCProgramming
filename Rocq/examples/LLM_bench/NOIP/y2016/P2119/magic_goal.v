From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2119 Require Import magic_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2119 Require Import magic_c_program_spec.
Import magic_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2119.magic_lib.
Local Open Scope sac_scope.

(*----- Function magic_array -----*)

Definition magic_array_safety_wit_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH6 : (Pre n m xs )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  (IntArray.full values m xs )
  **  (IntArray.undef_full frequency (n + 1 ) )
  **  (Int64Array.undef_full role_a (n + 1 ) )
  **  (Int64Array.undef_full role_b (n + 1 ) )
  **  (Int64Array.undef_full role_c (n + 1 ) )
  **  (Int64Array.undef_full role_d (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (IntArray.seg frequency 0 value f )
  **  (IntArray.undef_seg frequency value (n + 1 ) )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_3 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_4 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_5 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_c 0 (value + 1 ) ((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_c (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_7 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_d 0 (value + 1 ) ((@app Z) (dd) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_d (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_c 0 (value + 1 ) ((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_c (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
|--
  “ ((value + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value + 1 )) ”
.

Definition magic_array_safety_wit_8 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_d 0 (value + 1 ) ((@app Z) (dd) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_d (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_c 0 (value + 1 ) ((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_c (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_9 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  ((( &( "item" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (IntArray.seg frequency 0 value f )
  **  (IntArray.undef_seg frequency value (n + 1 ) )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_10 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth x f 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth x f 0) + 1 )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth x f 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth x f 0) + 1 )) ”
).

Definition magic_array_safety_wit_10_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth x f 0) + 1 ) <= INT_MAX) ”
.

Definition magic_array_safety_wit_10_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT_MIN) <= ((Znth x f 0) + 1 )) ”
.

Definition magic_array_safety_wit_11 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_12 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) ((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((item + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (item + 1 )) ”
.

Definition magic_array_safety_wit_13 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) ((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_14 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z)  (PreH1 : (item >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (0 <= item)) (PreH8 : (item <= m)) (PreH9 : (Pre n m xs )) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  ((( &( "gap" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_15 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (gap = 1)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((9 * gap ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((9 * gap ) + 2 )) ”
.

Definition magic_array_safety_wit_16 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((9 * gap ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((9 * gap ) + 2 )) ”
.

Definition magic_array_safety_wit_17 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (gap = 1)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((9 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (9 * gap )) ”
.

Definition magic_array_safety_wit_18 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((9 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (9 * gap )) ”
.

Definition magic_array_safety_wit_19 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition magic_array_safety_wit_20 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (gap = 1)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition magic_array_safety_wit_21 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition magic_array_safety_wit_22 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1667)) (PreH9 : (gap = 1)) (PreH10 : (Pre n m xs )) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH12 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition magic_array_safety_wit_23 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "right_pairs" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_24 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "right_pairs" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_25 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((n - (7 * gap ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - (7 * gap ) ) - 1 )) ”
.

Definition magic_array_safety_wit_26 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((n - (7 * gap ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - (7 * gap ) )) ”
.

Definition magic_array_safety_wit_27 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((7 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (7 * gap )) ”
.

Definition magic_array_safety_wit_28 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition magic_array_safety_wit_29 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_30 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((n - (7 * gap ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - (7 * gap ) ) - 1 )) ”
.

Definition magic_array_safety_wit_31 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((n - (7 * gap ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - (7 * gap ) )) ”
.

Definition magic_array_safety_wit_32 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((7 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (7 * gap )) ”
.

Definition magic_array_safety_wit_33 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition magic_array_safety_wit_34 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_35 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1666)) (PreH9 : (((9 * gap ) + 2 ) <= n)) (PreH10 : ((2 * gap ) <= b)) (PreH11 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH12 : (Pre n m xs )) (PreH13 : (0 <= right_pairs)) (PreH14 : (right_pairs <= (m * m ))) (PreH15 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH17 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((2 * gap ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * gap ) + 1 )) ”
.

Definition magic_array_safety_wit_36 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1666)) (PreH9 : (((9 * gap ) + 2 ) <= n)) (PreH10 : ((2 * gap ) <= b)) (PreH11 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH12 : (Pre n m xs )) (PreH13 : (0 <= right_pairs)) (PreH14 : (right_pairs <= (m * m ))) (PreH15 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH17 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((2 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * gap )) ”
.

Definition magic_array_safety_wit_37 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1666)) (PreH9 : (((9 * gap ) + 2 ) <= n)) (PreH10 : ((2 * gap ) <= b)) (PreH11 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH12 : (Pre n m xs )) (PreH13 : (0 <= right_pairs)) (PreH14 : (right_pairs <= (m * m ))) (PreH15 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH17 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition magic_array_safety_wit_38 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1666)) (PreH9 : (((9 * gap ) + 2 ) <= n)) (PreH10 : ((2 * gap ) <= b)) (PreH11 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH12 : (Pre n m xs )) (PreH13 : (0 <= right_pairs)) (PreH14 : (right_pairs <= (m * m ))) (PreH15 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH17 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_39 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((b + (6 * gap ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b + (6 * gap ) ) + 1 )) ”
.

Definition magic_array_safety_wit_40 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((b + (6 * gap ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + (6 * gap ) )) ”
.

Definition magic_array_safety_wit_41 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((6 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 * gap )) ”
.

Definition magic_array_safety_wit_42 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition magic_array_safety_wit_43 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_44 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((((b + (6 * gap ) ) + 1 ) + gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((b + (6 * gap ) ) + 1 ) + gap )) ”
.

Definition magic_array_safety_wit_45 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((b - (2 * gap ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b - (2 * gap ) )) ”
.

Definition magic_array_safety_wit_46 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((2 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * gap )) ”
.

Definition magic_array_safety_wit_47 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition magic_array_safety_wit_48 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) )) ”
).

Definition magic_array_safety_wit_48_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_48_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) )) ”
.

Definition magic_array_safety_wit_49 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) )) ”
).

Definition magic_array_safety_wit_49_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_49_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) )) ”
.

Definition magic_array_safety_wit_50 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) ”
).

Definition magic_array_safety_wit_50_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_50_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) ”
.

Definition magic_array_safety_wit_51 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) )) ”
).

Definition magic_array_safety_wit_51_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_51_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) )) ”
.

Definition magic_array_safety_wit_52 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) ”
).

Definition magic_array_safety_wit_52_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_52_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) ”
.

Definition magic_array_safety_wit_53 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) )) ”
).

Definition magic_array_safety_wit_53_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_53_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) )) ”
.

Definition magic_array_safety_wit_54 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (Int64Array.full role_b (n + 1 ) ((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((b - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b - 1 )) ”
.

Definition magic_array_safety_wit_55 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (Int64Array.full role_b (n + 1 ) ((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "a" ) )) # Int  |-> (b - (2 * gap ) ))
  **  ((( &( "d" ) )) # Int  |-> (((b + (6 * gap ) ) + 1 ) + gap ))
  **  ((( &( "c" ) )) # Int  |-> ((b + (6 * gap ) ) + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_56 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b < ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "left_pairs" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition magic_array_safety_wit_57 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b < ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "left_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((8 * gap ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((8 * gap ) + 2 )) ”
.

Definition magic_array_safety_wit_58 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b < ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "left_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((8 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 * gap )) ”
.

Definition magic_array_safety_wit_59 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b < ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "left_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition magic_array_safety_wit_60 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b < ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "left_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition magic_array_safety_wit_61 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (item = m)) (PreH7 : (1 <= gap)) (PreH8 : (gap <= 1666)) (PreH9 : (((9 * gap ) + 2 ) <= n)) (PreH10 : (b = (2 * gap ))) (PreH11 : (((8 * gap ) + 2 ) <= c)) (PreH12 : (c <= ((n - gap ) + 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : (0 <= left_pairs)) (PreH18 : (left_pairs <= (m * m ))) (PreH19 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH20 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH21 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + gap )) ”
.

Definition magic_array_safety_wit_62 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((c - (6 * gap ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c - (6 * gap ) ) - 1 )) ”
.

Definition magic_array_safety_wit_63 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c - (6 * gap ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c - (6 * gap ) )) ”
.

Definition magic_array_safety_wit_64 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((6 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 * gap )) ”
.

Definition magic_array_safety_wit_65 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition magic_array_safety_wit_66 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_67 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c - (6 * gap ) ) - 1 ) - (2 * gap ) )) ”
.

Definition magic_array_safety_wit_68 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((2 * gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * gap )) ”
.

Definition magic_array_safety_wit_69 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition magic_array_safety_wit_70 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + gap )) ”
.

Definition magic_array_safety_wit_71 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) )) ”
).

Definition magic_array_safety_wit_71_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_71_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) )) ”
.

Definition magic_array_safety_wit_72 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) )) ”
).

Definition magic_array_safety_wit_72_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_72_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) )) ”
.

Definition magic_array_safety_wit_73 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) ”
).

Definition magic_array_safety_wit_73_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_73_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) ”
.

Definition magic_array_safety_wit_74 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) )) ”
).

Definition magic_array_safety_wit_74_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_74_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((INT64_MIN) <= ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) )) ”
.

Definition magic_array_safety_wit_75 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) ”
).

Definition magic_array_safety_wit_75_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_75_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ ((INT64_MIN) <= ((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) ”
.

Definition magic_array_safety_wit_76 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ (((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) )) ”
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ (((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) )) ”
).

Definition magic_array_safety_wit_76_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ (((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) <= INT64_MAX) ”
.

Definition magic_array_safety_wit_76_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ ((INT64_MIN) <= ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) )) ”
.

Definition magic_array_safety_wit_77 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (Int64Array.full role_d (n + 1 ) ((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition magic_array_safety_wit_78 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (Int64Array.full role_d (n + 1 ) ((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "d" ) )) # Int  |-> (c + gap ))
  **  ((( &( "a" ) )) # Int  |-> (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ))
  **  ((( &( "b" ) )) # Int  |-> ((c - (6 * gap ) ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_safety_wit_79 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((gap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (gap + 1 )) ”
.

Definition magic_array_safety_wit_80 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition magic_array_entail_wit_1 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH6 : (Pre n m xs )),
  ((( &( "value" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  (IntArray.full values m xs )
  **  (IntArray.undef_full frequency (n + 1 ) )
  **  (Int64Array.undef_full role_a (n + 1 ) )
  **  (Int64Array.undef_full role_b (n + 1 ) )
  **  (Int64Array.undef_full role_c (n + 1 ) )
  **  (Int64Array.undef_full role_d (n + 1 ) )
|--
  EX (f: (@list Z))  (aa: (@list Z))  (bb: (@list Z))  (cc: (@list Z))  (dd: (@list Z))  (value: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= (n + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (IntArray.seg frequency 0 value f )
  **  (IntArray.undef_seg frequency value (n + 1 ) )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (xs)) = m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH7 : (Pre n m xs )),
  TT && emp 
|--
  “ forall (z : Z), (((0 <= z) /\ (z < 0)) -> (((((((@Znth Z) (z) ((@nil Z)) (0)) = 0) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0)) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0)) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0)) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0))) ”
  &&  emp
).

Definition magic_array_entail_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (xs)) = m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH7 : (Pre n m xs )),
  forall (z : Z), (((0 <= z) /\ (z < 0)) -> (((((((@Znth Z) (z) ((@nil Z)) (0)) = 0) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0)) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0)) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0)) /\ (((@Znth Z) (z) ((@nil Z)) (0)) = 0)))
.

Definition magic_array_entail_wit_2 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_d 0 (value + 1 ) ((@app Z) (dd) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_d (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_c 0 (value + 1 ) ((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_c (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> (value + 1 ))
  **  (IntArray.full values m xs )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (0 <= value_2) ”
  &&  “ (value_2 <= (n + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z < value_2)) -> (((((((@Znth Z) (z) (f_2) (0)) = 0) /\ (((@Znth Z) (z) (aa_2) (0)) = 0)) /\ (((@Znth Z) (z) (bb_2) (0)) = 0)) /\ (((@Znth Z) (z) (cc_2) (0)) = 0)) /\ (((@Znth Z) (z) (dd_2) (0)) = 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  (IntArray.full values m xs )
  **  (IntArray.seg frequency 0 value_2 f_2 )
  **  (IntArray.undef_seg frequency value_2 (n + 1 ) )
  **  (Int64Array.seg role_a 0 value_2 aa_2 )
  **  (Int64Array.undef_seg role_a value_2 (n + 1 ) )
  **  (Int64Array.seg role_b 0 value_2 bb_2 )
  **  (Int64Array.undef_seg role_b value_2 (n + 1 ) )
  **  (Int64Array.seg role_c 0 value_2 cc_2 )
  **  (Int64Array.undef_seg role_c value_2 (n + 1 ) )
  **  (Int64Array.seg role_d 0 value_2 dd_2 )
  **  (Int64Array.undef_seg role_d value_2 (n + 1 ) )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH3 : (((@Zlength Z) (((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH4 : (((@Zlength Z) (((@app Z) (dd) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH5 : (((@Zlength Z) (((@app Z) (f) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (value <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (0 <= value)) (PreH13 : (value <= (n + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  TT && emp 
|--
  “ forall (z : Z), (((0 <= z) /\ (z < (value + 1 ))) -> (((((((@Znth Z) (z) (((@app Z) (f) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0) /\ (((@Znth Z) (z) (((@app Z) (aa) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) /\ (((@Znth Z) (z) (((@app Z) (bb) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) /\ (((@Znth Z) (z) (((@app Z) (cc) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) /\ (((@Znth Z) (z) (((@app Z) (dd) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))) ”
  &&  emp
).

Definition magic_array_entail_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH3 : (((@Zlength Z) (((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH4 : (((@Zlength Z) (((@app Z) (dd) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH5 : (((@Zlength Z) (((@app Z) (f) (((@cons Z) (0) ((@nil Z))))))) = ((value + 1 ) - 0 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (value <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (0 <= value)) (PreH13 : (value <= (n + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  forall (z : Z), (((0 <= z) /\ (z < (value + 1 ))) -> (((((((@Znth Z) (z) (((@app Z) (f) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0) /\ (((@Znth Z) (z) (((@app Z) (aa) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) /\ (((@Znth Z) (z) (((@app Z) (bb) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) /\ (((@Znth Z) (z) (((@app Z) (cc) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) /\ (((@Znth Z) (z) (((@app Z) (dd) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)))
.

Definition magic_array_entail_wit_3 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  ((( &( "item" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full values m xs )
  **  (IntArray.seg frequency 0 value f )
  **  (IntArray.undef_seg frequency value (n + 1 ) )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (0 <= item) ”
  &&  “ (item <= m) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= item)) /\ (((@Znth Z) (z) (aa_2) (0)) = 0)) /\ (((@Znth Z) (z) (bb_2) (0)) = 0)) /\ (((@Znth Z) (z) (cc_2) (0)) = 0)) /\ (((@Znth Z) (z) (dd_2) (0)) = 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (((@Zlength Z) (dd)) = (value - 0 ))) (PreH2 : (((@Zlength Z) (cc)) = (value - 0 ))) (PreH3 : (((@Zlength Z) (bb)) = (value - 0 ))) (PreH4 : (((@Zlength Z) (aa)) = (value - 0 ))) (PreH5 : (((@Zlength Z) (f)) = (value - 0 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (value > n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (0 <= value)) (PreH13 : (value <= (n + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  TT && emp 
|--
  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (0) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= 0)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  emp
).

Definition magic_array_entail_wit_3_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (((@Zlength Z) (dd)) = (value - 0 ))) (PreH2 : (((@Zlength Z) (cc)) = (value - 0 ))) (PreH3 : (((@Zlength Z) (bb)) = (value - 0 ))) (PreH4 : (((@Zlength Z) (aa)) = (value - 0 ))) (PreH5 : (((@Zlength Z) (f)) = (value - 0 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (value > n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (0 <= value)) (PreH13 : (value <= (n + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH16 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (0) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= 0)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))
.

Definition magic_array_entail_wit_4 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z)  (PreH1 : (item < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (0 <= item)) (PreH8 : (item <= m)) (PreH9 : (Pre n m xs )) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full values m xs )
  **  ((( &( "x" ) )) # Int  |-> (Znth item xs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (x: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (0 <= item_2) ”
  &&  “ (item_2 < m) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (x = ((@Znth Z) (item_2) (xs) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item_2) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= item_2)) /\ (((@Znth Z) (z) (aa_2) (0)) = 0)) /\ (((@Znth Z) (z) (bb_2) (0)) = 0)) /\ (((@Znth Z) (z) (cc_2) (0)) = 0)) /\ (((@Znth Z) (z) (dd_2) (0)) = 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (item < m)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (0 <= item)) (PreH14 : (item <= m)) (PreH15 : (Pre n m xs )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  TT && emp 
|--
  “ (((@Znth Z) (item) (xs) (0)) <= n) ”
  &&  “ (1 <= ((@Znth Z) (item) (xs) (0))) ”
  &&  emp
).

Definition magic_array_entail_wit_4_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (item < m)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (0 <= item)) (PreH14 : (item <= m)) (PreH15 : (Pre n m xs )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (((@Znth Z) (item) (xs) (0)) <= n)
.

Definition magic_array_entail_wit_4_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (item < m)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (0 <= item)) (PreH14 : (item <= m)) (PreH15 : (Pre n m xs )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (1 <= ((@Znth Z) (item) (xs) (0)))
.

Definition magic_array_entail_wit_5 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) ((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> (item + 1 ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (0 <= item_2) ”
  &&  “ (item_2 <= m) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item_2) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= item_2)) /\ (((@Znth Z) (z) (aa_2) (0)) = 0)) /\ (((@Znth Z) (z) (bb_2) (0)) = 0)) /\ (((@Znth Z) (z) (cc_2) (0)) = 0)) /\ (((@Znth Z) (z) (dd_2) (0)) = 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f)))) = (n + 1 ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 15000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 40000)) (PreH11 : (value = (n + 1 ))) (PreH12 : (0 <= item)) (PreH13 : (item < m)) (PreH14 : (Pre n m xs )) (PreH15 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH19 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  TT && emp 
|--
  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f))) (0)) = (ItemMultiplicity (((@sublist Z) (0) ((item + 1 )) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f))) (0)) <= (item + 1 ))) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  emp
).

Definition magic_array_entail_wit_5_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f)))) = (n + 1 ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 15000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 40000)) (PreH11 : (value = (n + 1 ))) (PreH12 : (0 <= item)) (PreH13 : (item < m)) (PreH14 : (Pre n m xs )) (PreH15 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH19 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f))) (0)) = (ItemMultiplicity (((@sublist Z) (0) ((item + 1 )) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) (x) (((Znth x f 0) + 1 )) (f))) (0)) <= (item + 1 ))) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))
.

Definition magic_array_entail_wit_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z)  (PreH1 : (item >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (0 <= item)) (PreH8 : (item <= m)) (PreH9 : (Pre n m xs )) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  ((( &( "gap" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  (EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (gap: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (item_2 = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1667) ”
  &&  “ (((9 * (gap - 1 ) ) + 2 ) <= n) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap n 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 ))
  ||
  (EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_3: Z)  (item_3: Z)  (gap_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_3 = (n + 1 )) ”
  &&  “ (item_3 = m) ”
  &&  “ (1 <= gap_2) ”
  &&  “ (gap_2 <= 1667) ”
  &&  “ (gap_2 = 1) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_2 n 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_3)
  **  ((( &( "item" ) )) # Int  |-> item_3)
  **  ((( &( "gap" ) )) # Int  |-> gap_2)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 ))
.

Definition magic_array_entail_wit_7_1 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |-> ((n - (7 * gap ) ) - 1 ))
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (gap_2: Z)  (b: Z)  (right_pairs: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (item_2 = m) ”
  &&  “ (1 <= gap_2) ”
  &&  “ (gap_2 <= 1666) ”
  &&  “ (((9 * gap_2 ) + 2 ) <= n) ”
  &&  “ ((2 * gap_2 ) <= b) ”
  &&  “ (b <= ((n - (7 * gap_2 ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap_2) (((b + (6 * gap_2 ) ) + 2 )) (((n - gap_2 ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_2 b 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "gap" ) )) # Int  |-> gap_2)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  TT && emp 
|--
  “ (MagicRoleTotals n xs aa bb cc dd gap ((n - (7 * gap ) ) - 1 ) 0 ) ”
  &&  “ ((MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))) <= (m * m )) ”
  &&  “ (0 <= (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  emp
).

Definition magic_array_entail_wit_7_1_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (MagicRoleTotals n xs aa bb cc dd gap ((n - (7 * gap ) ) - 1 ) 0 )
.

Definition magic_array_entail_wit_7_1_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))) <= (m * m ))
.

Definition magic_array_entail_wit_7_1_split_goal_3 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 <= (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_7_1_split_goal_4 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_7_1_split_goal_5 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_7_1_split_goal_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_7_1_split_goal_7 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (gap) (((((n - (7 * gap ) ) - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_7_2 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((( &( "b" ) )) # Int  |-> ((n - (7 * gap ) ) - 1 ))
  **  ((( &( "right_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (gap_2: Z)  (b: Z)  (right_pairs: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (item_2 = m) ”
  &&  “ (1 <= gap_2) ”
  &&  “ (gap_2 <= 1666) ”
  &&  “ (((9 * gap_2 ) + 2 ) <= n) ”
  &&  “ ((2 * gap_2 ) <= b) ”
  &&  “ (b <= ((n - (7 * gap_2 ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap_2) (((b + (6 * gap_2 ) ) + 2 )) (((n - gap_2 ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_2 b 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "gap" ) )) # Int  |-> gap_2)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  TT && emp 
|--
  “ (MagicRoleTotals n xs aa bb cc dd 1 ((n - (7 * 1 ) ) - 1 ) 0 ) ”
  &&  “ ((MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 ))) <= (m * m )) ”
  &&  “ (0 <= (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 )))) ”
  &&  “ (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 )))) ”
  &&  emp
).

Definition magic_array_entail_wit_7_2_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (MagicRoleTotals n xs aa bb cc dd 1 ((n - (7 * 1 ) ) - 1 ) 0 )
.

Definition magic_array_entail_wit_7_2_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  ((MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 ))) <= (m * m ))
.

Definition magic_array_entail_wit_7_2_split_goal_3 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 <= (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 ))))
.

Definition magic_array_entail_wit_7_2_split_goal_4 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 ))))
.

Definition magic_array_entail_wit_7_2_split_goal_5 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 ))))
.

Definition magic_array_entail_wit_7_2_split_goal_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 ))))
.

Definition magic_array_entail_wit_7_2_split_goal_7 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (((9 * gap ) + 2 ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1667)) (PreH16 : (gap = 1)) (PreH17 : (Pre n m xs )) (PreH18 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH19 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (0 = (MagicRightPairs (xs) (1) (((((n - (7 * 1 ) ) - 1 ) + (6 * 1 ) ) + 2 )) (((n - 1 ) + 1 ))))
.

Definition magic_array_entail_wit_8 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (Int64Array.full role_b (n + 1 ) ((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> (b - 1 ))
  **  ((( &( "right_pairs" ) )) # Int64  |-> (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (gap_2: Z)  (b_2: Z)  (right_pairs_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (item_2 = m) ”
  &&  “ (1 <= gap_2) ”
  &&  “ (gap_2 <= 1666) ”
  &&  “ (((9 * gap_2 ) + 2 ) <= n) ”
  &&  “ ((2 * gap_2 ) <= b_2) ”
  &&  “ (b_2 <= ((n - (7 * gap_2 ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs_2) ”
  &&  “ (right_pairs_2 <= (m * m )) ”
  &&  “ (right_pairs_2 = (MagicRightPairs (xs) (gap_2) (((b_2 + (6 * gap_2 ) ) + 2 )) (((n - gap_2 ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_2 b_2 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "gap" ) )) # Int  |-> gap_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs_2)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  TT && emp 
|--
  “ (MagicRoleTotals n xs ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) ((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)) cc dd gap (b - 1 ) 0 ) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa))) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb))) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ ((MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))) <= (m * m )) ”
  &&  “ (0 <= (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  emp
).

Definition magic_array_entail_wit_8_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (MagicRoleTotals n xs ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) ((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)) cc dd gap (b - 1 ) 0 )
.

Definition magic_array_entail_wit_8_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa))) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb))) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))
.

Definition magic_array_entail_wit_8_split_goal_3 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))) <= (m * m ))
.

Definition magic_array_entail_wit_8_split_goal_4 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (0 <= (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_8_split_goal_5 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_8_split_goal_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_8_split_goal_7 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_8_split_goal_8 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (b) (((Znth b bb 0) + ((Znth (b - (2 * gap ) ) f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (bb)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : (b >= ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) = (MagicRightPairs (xs) (gap) ((((b - 1 ) + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_9 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b < ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((( &( "c" ) )) # Int  |-> ((8 * gap ) + 2 ))
  **  ((( &( "left_pairs" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (gap_2: Z)  (b_2: Z)  (c: Z)  (right_pairs_2: Z)  (left_pairs: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (item_2 = m) ”
  &&  “ (1 <= gap_2) ”
  &&  “ (gap_2 <= 1666) ”
  &&  “ (((9 * gap_2 ) + 2 ) <= n) ”
  &&  “ (b_2 = (2 * gap_2 )) ”
  &&  “ (((8 * gap_2 ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap_2 ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs_2) ”
  &&  “ (right_pairs_2 <= (m * m )) ”
  &&  “ (right_pairs_2 = (MagicRightPairs (xs) (gap_2) (((8 * gap_2 ) + 2 )) (((n - gap_2 ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap_2) (((2 * gap_2 ) + 1 )) (((c - (6 * gap_2 ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_2 (2 * gap_2 ) c ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "gap" ) )) # Int  |-> gap_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs_2)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  TT && emp 
|--
  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) ((8 * gap ) + 2 ) ) ”
  &&  “ ((MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 ))) <= (m * m )) ”
  &&  “ (0 <= (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ ((MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))) <= (m * m )) ”
  &&  “ (0 <= (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 )))) ”
  &&  emp
).

Definition magic_array_entail_wit_9_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) ((8 * gap ) + 2 ) )
.

Definition magic_array_entail_wit_9_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 ))) <= (m * m ))
.

Definition magic_array_entail_wit_9_split_goal_3 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (0 <= (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_4 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  ((MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))) <= (m * m ))
.

Definition magic_array_entail_wit_9_split_goal_5 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (0 <= (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_7 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_8 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_9 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_10 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_11 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))
.

Definition magic_array_entail_wit_9_split_goal_12 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (((@Zlength Z) (dd)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (cc)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (xs)) = m)) (PreH7 : (b < ((2 * gap ) + 1 ))) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : ((2 * gap ) <= b)) (PreH18 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH19 : (Pre n m xs )) (PreH20 : (0 <= right_pairs)) (PreH21 : (right_pairs <= (m * m ))) (PreH22 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH23 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH24 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (0 = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((((8 * gap ) + 2 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_10 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (Int64Array.full role_d (n + 1 ) ((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> gap)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> (c + 1 ))
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs)
  **  ((( &( "left_pairs" ) )) # Int64  |-> (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ))
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (gap_2: Z)  (b_2: Z)  (c_2: Z)  (right_pairs_2: Z)  (left_pairs_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (item_2 = m) ”
  &&  “ (1 <= gap_2) ”
  &&  “ (gap_2 <= 1666) ”
  &&  “ (((9 * gap_2 ) + 2 ) <= n) ”
  &&  “ (b_2 = (2 * gap_2 )) ”
  &&  “ (((8 * gap_2 ) + 2 ) <= c_2) ”
  &&  “ (c_2 <= ((n - gap_2 ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs_2) ”
  &&  “ (right_pairs_2 <= (m * m )) ”
  &&  “ (right_pairs_2 = (MagicRightPairs (xs) (gap_2) (((8 * gap_2 ) + 2 )) (((n - gap_2 ) + 1 )))) ”
  &&  “ (0 <= left_pairs_2) ”
  &&  “ (left_pairs_2 <= (m * m )) ”
  &&  “ (left_pairs_2 = (MagicLeftPairs (xs) (gap_2) (((2 * gap_2 ) + 1 )) (((c_2 - (6 * gap_2 ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_2 (2 * gap_2 ) c_2 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "gap" ) )) # Int  |-> gap_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "c" ) )) # Int  |-> c_2)
  **  ((( &( "right_pairs" ) )) # Int64  |-> right_pairs_2)
  **  ((( &( "left_pairs" ) )) # Int64  |-> left_pairs_2)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  TT && emp 
|--
  “ (MagicRoleTotals n xs aa bb ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) ((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)) gap (2 * gap ) (c + 1 ) ) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc))) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd))) (0)) <= ((m * m ) * m )))) ”
  &&  “ ((MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 ))) <= (m * m )) ”
  &&  “ (0 <= (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 )))) ”
  &&  “ ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 )))) ”
  &&  emp
).

Definition magic_array_entail_wit_10_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (MagicRoleTotals n xs aa bb ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) ((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)) gap (2 * gap ) (c + 1 ) )
.

Definition magic_array_entail_wit_10_split_goal_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc))) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd))) (0)))) /\ (((@Znth Z) (z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd))) (0)) <= ((m * m ) * m ))))
.

Definition magic_array_entail_wit_10_split_goal_3 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 ))) <= (m * m ))
.

Definition magic_array_entail_wit_10_split_goal_4 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (0 <= (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_10_split_goal_5 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_10_split_goal_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_10_split_goal_7 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_10_split_goal_8 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : (((@Zlength Z) (bb)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (aa)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)))) = (n + 1 ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) ((c + gap )) (((Znth (c + gap ) dd 0) + ((Znth c f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (dd)))) = (n + 1 ))) (PreH5 : (((@Zlength Z) (xs)) = m)) (PreH6 : (((@Zlength Z) (f)) = (n + 1 ))) (PreH7 : ((c + gap ) <= n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 15000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 40000)) (PreH12 : (value = (n + 1 ))) (PreH13 : (item = m)) (PreH14 : (1 <= gap)) (PreH15 : (gap <= 1666)) (PreH16 : (((9 * gap ) + 2 ) <= n)) (PreH17 : (b = (2 * gap ))) (PreH18 : (((8 * gap ) + 2 ) <= c)) (PreH19 : (c <= ((n - gap ) + 1 ))) (PreH20 : (Pre n m xs )) (PreH21 : (0 <= right_pairs)) (PreH22 : (right_pairs <= (m * m ))) (PreH23 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH24 : (0 <= left_pairs)) (PreH25 : (left_pairs <= (m * m ))) (PreH26 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH27 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH28 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) ((((c + 1 ) - (6 * gap ) ) - 1 ))))
.

Definition magic_array_entail_wit_11 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "item" ) )) # Int  |-> item)
  **  ((( &( "gap" ) )) # Int  |-> (gap + 1 ))
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  (EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_2: Z)  (item_2: Z)  (gap_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_2 = (n + 1 )) ”
  &&  “ (item_2 = m) ”
  &&  “ (1 <= gap_2) ”
  &&  “ (gap_2 <= 1667) ”
  &&  “ (((9 * (gap_2 - 1 ) ) + 2 ) <= n) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_2 n 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "item" ) )) # Int  |-> item_2)
  **  ((( &( "gap" ) )) # Int  |-> gap_2)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 ))
  ||
  (EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z))  (value_3: Z)  (item_3: Z)  (gap_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value_3 = (n + 1 )) ”
  &&  “ (item_3 = m) ”
  &&  “ (1 <= gap_3) ”
  &&  “ (gap_3 <= 1667) ”
  &&  “ (gap_3 = 1) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f_2) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f_2) (0)))) /\ (((@Znth Z) (z) (f_2) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa_2) (0)))) /\ (((@Znth Z) (z) (aa_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb_2) (0)))) /\ (((@Znth Z) (z) (bb_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc_2) (0)))) /\ (((@Znth Z) (z) (cc_2) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd_2) (0)))) /\ (((@Znth Z) (z) (dd_2) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa_2 bb_2 cc_2 dd_2 gap_3 n 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "frequency" ) )) # Ptr  |-> frequency)
  **  ((( &( "role_a" ) )) # Ptr  |-> role_a)
  **  ((( &( "role_b" ) )) # Ptr  |-> role_b)
  **  ((( &( "role_c" ) )) # Ptr  |-> role_c)
  **  ((( &( "role_d" ) )) # Ptr  |-> role_d)
  **  ((( &( "value" ) )) # Int  |-> value_3)
  **  ((( &( "item" ) )) # Int  |-> item_3)
  **  ((( &( "gap" ) )) # Int  |-> gap_3)
  **  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 ))
.

Definition magic_array_return_wit_1 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z)) ,
  “ (Spec xs aa_2 bb_2 cc_2 dd_2 ) ”
  &&  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  TT && emp 
|--
  “ (Spec xs aa bb cc dd ) ”
  &&  emp
).

Definition magic_array_return_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (((9 * (gap - 1 ) ) + 2 ) <= n)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (Spec xs aa bb cc dd )
.

Definition magic_array_return_wit_2 :=
(
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  EX (f_2: (@list Z))  (aa_2: (@list Z))  (bb_2: (@list Z))  (cc_2: (@list Z))  (dd_2: (@list Z)) ,
  “ (Spec xs aa_2 bb_2 cc_2 dd_2 ) ”
  &&  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f_2 )
  **  (Int64Array.full role_a (n + 1 ) aa_2 )
  **  (Int64Array.full role_b (n + 1 ) bb_2 )
  **  (Int64Array.full role_c (n + 1 ) cc_2 )
  **  (Int64Array.full role_d (n + 1 ) dd_2 )
) \/
(
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  TT && emp 
|--
  “ (Spec xs aa bb cc dd ) ”
  &&  emp
).

Definition magic_array_return_wit_2_split_goal_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z)  (PreH1 : (((9 * gap ) + 2 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1667)) (PreH10 : (gap = 1)) (PreH11 : (Pre n m xs )) (PreH12 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH13 : (MagicRoleTotals n xs aa bb cc dd gap n 0 )),
  (Spec xs aa bb cc dd )
.

Definition magic_array_partial_solve_wit_1 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full values m xs )
  **  (IntArray.seg frequency 0 value f )
  **  (IntArray.undef_seg frequency value (n + 1 ) )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (value <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= (n + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((frequency + (value * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (IntArray.seg frequency 0 value f )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
.

Definition magic_array_partial_solve_wit_2 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.undef_seg role_a value (n + 1 ) )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (value <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= (n + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((role_a + (value * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_a 0 value aa )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
.

Definition magic_array_partial_solve_wit_3 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.undef_seg role_b value (n + 1 ) )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (value <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= (n + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((role_b + (value * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_b 0 value bb )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
.

Definition magic_array_partial_solve_wit_4 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.undef_seg role_c value (n + 1 ) )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (value <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= (n + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((role_c + (value * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg role_c (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_c 0 value cc )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
.

Definition magic_array_partial_solve_wit_5 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z)  (PreH1 : (value <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (0 <= value)) (PreH7 : (value <= (n + 1 ))) (PreH8 : (Pre n m xs )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH10 : forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (Int64Array.seg role_c 0 (value + 1 ) ((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_c (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_d 0 value dd )
  **  (Int64Array.undef_seg role_d value (n + 1 ) )
|--
  “ (value <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= (n + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z < value)) -> (((((((@Znth Z) (z) (f) (0)) = 0) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((role_d + (value * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg role_d (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_c 0 (value + 1 ) ((@app Z) (cc) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_c (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_b 0 (value + 1 ) ((@app Z) (bb) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_b (value + 1 ) (n + 1 ) )
  **  (Int64Array.seg role_a 0 (value + 1 ) ((@app Z) (aa) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg role_a (value + 1 ) (n + 1 ) )
  **  (IntArray.seg frequency 0 (value + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg frequency (value + 1 ) (n + 1 ) )
  **  (IntArray.full values m xs )
  **  (Int64Array.seg role_d 0 value dd )
.

Definition magic_array_partial_solve_wit_6 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z)  (PreH1 : (item < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (0 <= item)) (PreH8 : (item <= m)) (PreH9 : (Pre n m xs )) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH11 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (item < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (0 <= item) ”
  &&  “ (item <= m) ”
  &&  “ (Pre n m xs ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((values + (item * sizeof(INT)))) # Int  |-> (Znth item xs 0))
  **  (IntArray.missing_i values item 0 m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_7 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (0 <= item) ”
  &&  “ (item < m) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (x = ((@Znth Z) (item) (xs) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((frequency + (x * sizeof(INT)))) # Int  |-> (Znth x f 0))
  **  (IntArray.missing_i frequency x 0 (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_8 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 15000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 40000)) (PreH5 : (value = (n + 1 ))) (PreH6 : (0 <= item)) (PreH7 : (item < m)) (PreH8 : (Pre n m xs )) (PreH9 : (x = ((@Znth Z) (item) (xs) (0)))) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n)))) (PreH13 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0)))),
  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (0 <= item) ”
  &&  “ (item < m) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (x = ((@Znth Z) (item) (xs) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (((@sublist Z) (0) (item) (xs))) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= item)) /\ (((@Znth Z) (z) (aa) (0)) = 0)) /\ (((@Znth Z) (z) (bb) (0)) = 0)) /\ (((@Znth Z) (z) (cc) (0)) = 0)) /\ (((@Znth Z) (z) (dd) (0)) = 0))) ”
  &&  (((frequency + (x * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i frequency x 0 (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_9 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((frequency + (((b + (6 * gap ) ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((b + (6 * gap ) ) + 1 ) f 0))
  **  (IntArray.missing_i frequency ((b + (6 * gap ) ) + 1 ) 0 (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_10 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((frequency + ((((b + (6 * gap ) ) + 1 ) + gap ) * sizeof(INT)))) # Int  |-> (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0))
  **  (IntArray.missing_i frequency (((b + (6 * gap ) ) + 1 ) + gap ) 0 (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_11 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((role_a + ((b - (2 * gap ) ) * sizeof(INT64)))) # Int64  |-> (Znth (b - (2 * gap ) ) aa 0))
  **  (Int64Array.missing_i role_a (b - (2 * gap ) ) 0 (n + 1 ) aa )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_12 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (Int64Array.full role_a (n + 1 ) aa )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((frequency + (b * sizeof(INT)))) # Int  |-> (Znth b f 0))
  **  (IntArray.missing_i frequency b 0 (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_13 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((role_a + ((b - (2 * gap ) ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i role_a (b - (2 * gap ) ) 0 (n + 1 ) aa )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_14 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((role_b + (b * sizeof(INT64)))) # Int64  |-> (Znth b bb 0))
  **  (Int64Array.missing_i role_b b 0 (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_15 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((frequency + ((b - (2 * gap ) ) * sizeof(INT)))) # Int  |-> (Znth (b - (2 * gap ) ) f 0))
  **  (IntArray.missing_i frequency (b - (2 * gap ) ) 0 (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_16 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (right_pairs: Z)  (PreH1 : (b >= ((2 * gap ) + 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : ((2 * gap ) <= b)) (PreH12 : (b <= ((n - (7 * gap ) ) - 1 ))) (PreH13 : (Pre n m xs )) (PreH14 : (0 <= right_pairs)) (PreH15 : (right_pairs <= (m * m ))) (PreH16 : (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 ))))) (PreH17 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH18 : (MagicRoleTotals n xs aa bb cc dd gap b 0 )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ (b >= ((2 * gap ) + 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ ((2 * gap ) <= b) ”
  &&  “ (b <= ((n - (7 * gap ) ) - 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((b + (6 * gap ) ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap b 0 ) ”
  &&  (((role_b + (b * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i role_b b 0 (n + 1 ) bb )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) ((@replace_Znth Z) ((b - (2 * gap ) )) (((Znth (b - (2 * gap ) ) aa 0) + ((Znth b f 0) * (right_pairs + ((Znth ((b + (6 * gap ) ) + 1 ) f 0) * (Znth (((b + (6 * gap ) ) + 1 ) + gap ) f 0) ) ) ) )) (aa)) )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_17 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((frequency + ((((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) * sizeof(INT)))) # Int  |-> (Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0))
  **  (IntArray.missing_i frequency (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) 0 (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_18 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((frequency + (((c - (6 * gap ) ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth ((c - (6 * gap ) ) - 1 ) f 0))
  **  (IntArray.missing_i frequency ((c - (6 * gap ) ) - 1 ) 0 (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_19 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((role_c + (c * sizeof(INT64)))) # Int64  |-> (Znth c cc 0))
  **  (Int64Array.missing_i role_c c 0 (n + 1 ) cc )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_20 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (Int64Array.full role_c (n + 1 ) cc )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((frequency + ((c + gap ) * sizeof(INT)))) # Int  |-> (Znth (c + gap ) f 0))
  **  (IntArray.missing_i frequency (c + gap ) 0 (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_21 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((role_c + (c * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i role_c c 0 (n + 1 ) cc )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
.

Definition magic_array_partial_solve_wit_22 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_d (n + 1 ) dd )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((role_d + ((c + gap ) * sizeof(INT64)))) # Int64  |-> (Znth (c + gap ) dd 0))
  **  (Int64Array.missing_i role_d (c + gap ) 0 (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
.

Definition magic_array_partial_solve_wit_23 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((frequency + (c * sizeof(INT)))) # Int  |-> (Znth c f 0))
  **  (IntArray.missing_i frequency c 0 (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
.

Definition magic_array_partial_solve_wit_24 :=
forall (xs: (@list Z)) (n: Z) (m: Z) (values: Z) (frequency: Z) (role_a: Z) (role_b: Z) (role_c: Z) (role_d: Z) (f: (@list Z)) (aa: (@list Z)) (bb: (@list Z)) (cc: (@list Z)) (dd: (@list Z)) (value: Z) (item: Z) (gap: Z) (b: Z) (c: Z) (right_pairs: Z) (left_pairs: Z)  (PreH1 : ((c + gap ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 15000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 40000)) (PreH6 : (value = (n + 1 ))) (PreH7 : (item = m)) (PreH8 : (1 <= gap)) (PreH9 : (gap <= 1666)) (PreH10 : (((9 * gap ) + 2 ) <= n)) (PreH11 : (b = (2 * gap ))) (PreH12 : (((8 * gap ) + 2 ) <= c)) (PreH13 : (c <= ((n - gap ) + 1 ))) (PreH14 : (Pre n m xs )) (PreH15 : (0 <= right_pairs)) (PreH16 : (right_pairs <= (m * m ))) (PreH17 : (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 ))))) (PreH18 : (0 <= left_pairs)) (PreH19 : (left_pairs <= (m * m ))) (PreH20 : (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 ))))) (PreH21 : forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m ))))) (PreH22 : (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c )),
  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_d (n + 1 ) dd )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
|--
  “ ((c + gap ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ (value = (n + 1 )) ”
  &&  “ (item = m) ”
  &&  “ (1 <= gap) ”
  &&  “ (gap <= 1666) ”
  &&  “ (((9 * gap ) + 2 ) <= n) ”
  &&  “ (b = (2 * gap )) ”
  &&  “ (((8 * gap ) + 2 ) <= c) ”
  &&  “ (c <= ((n - gap ) + 1 )) ”
  &&  “ (Pre n m xs ) ”
  &&  “ (0 <= right_pairs) ”
  &&  “ (right_pairs <= (m * m )) ”
  &&  “ (right_pairs = (MagicRightPairs (xs) (gap) (((8 * gap ) + 2 )) (((n - gap ) + 1 )))) ”
  &&  “ (0 <= left_pairs) ”
  &&  “ (left_pairs <= (m * m )) ”
  &&  “ (left_pairs = (MagicLeftPairs (xs) (gap) (((2 * gap ) + 1 )) (((c - (6 * gap ) ) - 1 )))) ”
  &&  “ forall (z : Z), (((0 <= z) /\ (z <= n)) -> (((((((((((((@Znth Z) (z) (f) (0)) = (ItemMultiplicity (xs) (z))) /\ (0 <= ((@Znth Z) (z) (f) (0)))) /\ (((@Znth Z) (z) (f) (0)) <= m)) /\ (0 <= ((@Znth Z) (z) (aa) (0)))) /\ (((@Znth Z) (z) (aa) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (bb) (0)))) /\ (((@Znth Z) (z) (bb) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (cc) (0)))) /\ (((@Znth Z) (z) (cc) (0)) <= ((m * m ) * m ))) /\ (0 <= ((@Znth Z) (z) (dd) (0)))) /\ (((@Znth Z) (z) (dd) (0)) <= ((m * m ) * m )))) ”
  &&  “ (MagicRoleTotals n xs aa bb cc dd gap (2 * gap ) c ) ”
  &&  (((role_d + ((c + gap ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i role_d (c + gap ) 0 (n + 1 ) dd )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_c (n + 1 ) ((@replace_Znth Z) (c) (((Znth c cc 0) + ((Znth (c + gap ) f 0) * (left_pairs + ((Znth (((c - (6 * gap ) ) - 1 ) - (2 * gap ) ) f 0) * (Znth ((c - (6 * gap ) ) - 1 ) f 0) ) ) ) )) (cc)) )
  **  (IntArray.full values m xs )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
.

Module Type VC_Correct.


Axiom proof_of_magic_array_safety_wit_1 : magic_array_safety_wit_1.
Axiom proof_of_magic_array_safety_wit_2 : magic_array_safety_wit_2.
Axiom proof_of_magic_array_safety_wit_3 : magic_array_safety_wit_3.
Axiom proof_of_magic_array_safety_wit_4 : magic_array_safety_wit_4.
Axiom proof_of_magic_array_safety_wit_5 : magic_array_safety_wit_5.
Axiom proof_of_magic_array_safety_wit_6 : magic_array_safety_wit_6.
Axiom proof_of_magic_array_safety_wit_7 : magic_array_safety_wit_7.
Axiom proof_of_magic_array_safety_wit_8 : magic_array_safety_wit_8.
Axiom proof_of_magic_array_safety_wit_9 : magic_array_safety_wit_9.
Axiom proof_of_magic_array_safety_wit_10 : magic_array_safety_wit_10.
Axiom proof_of_magic_array_safety_wit_11 : magic_array_safety_wit_11.
Axiom proof_of_magic_array_safety_wit_12 : magic_array_safety_wit_12.
Axiom proof_of_magic_array_safety_wit_13 : magic_array_safety_wit_13.
Axiom proof_of_magic_array_safety_wit_14 : magic_array_safety_wit_14.
Axiom proof_of_magic_array_safety_wit_15 : magic_array_safety_wit_15.
Axiom proof_of_magic_array_safety_wit_16 : magic_array_safety_wit_16.
Axiom proof_of_magic_array_safety_wit_17 : magic_array_safety_wit_17.
Axiom proof_of_magic_array_safety_wit_18 : magic_array_safety_wit_18.
Axiom proof_of_magic_array_safety_wit_19 : magic_array_safety_wit_19.
Axiom proof_of_magic_array_safety_wit_20 : magic_array_safety_wit_20.
Axiom proof_of_magic_array_safety_wit_21 : magic_array_safety_wit_21.
Axiom proof_of_magic_array_safety_wit_22 : magic_array_safety_wit_22.
Axiom proof_of_magic_array_safety_wit_23 : magic_array_safety_wit_23.
Axiom proof_of_magic_array_safety_wit_24 : magic_array_safety_wit_24.
Axiom proof_of_magic_array_safety_wit_25 : magic_array_safety_wit_25.
Axiom proof_of_magic_array_safety_wit_26 : magic_array_safety_wit_26.
Axiom proof_of_magic_array_safety_wit_27 : magic_array_safety_wit_27.
Axiom proof_of_magic_array_safety_wit_28 : magic_array_safety_wit_28.
Axiom proof_of_magic_array_safety_wit_29 : magic_array_safety_wit_29.
Axiom proof_of_magic_array_safety_wit_30 : magic_array_safety_wit_30.
Axiom proof_of_magic_array_safety_wit_31 : magic_array_safety_wit_31.
Axiom proof_of_magic_array_safety_wit_32 : magic_array_safety_wit_32.
Axiom proof_of_magic_array_safety_wit_33 : magic_array_safety_wit_33.
Axiom proof_of_magic_array_safety_wit_34 : magic_array_safety_wit_34.
Axiom proof_of_magic_array_safety_wit_35 : magic_array_safety_wit_35.
Axiom proof_of_magic_array_safety_wit_36 : magic_array_safety_wit_36.
Axiom proof_of_magic_array_safety_wit_37 : magic_array_safety_wit_37.
Axiom proof_of_magic_array_safety_wit_38 : magic_array_safety_wit_38.
Axiom proof_of_magic_array_safety_wit_39 : magic_array_safety_wit_39.
Axiom proof_of_magic_array_safety_wit_40 : magic_array_safety_wit_40.
Axiom proof_of_magic_array_safety_wit_41 : magic_array_safety_wit_41.
Axiom proof_of_magic_array_safety_wit_42 : magic_array_safety_wit_42.
Axiom proof_of_magic_array_safety_wit_43 : magic_array_safety_wit_43.
Axiom proof_of_magic_array_safety_wit_44 : magic_array_safety_wit_44.
Axiom proof_of_magic_array_safety_wit_45 : magic_array_safety_wit_45.
Axiom proof_of_magic_array_safety_wit_46 : magic_array_safety_wit_46.
Axiom proof_of_magic_array_safety_wit_47 : magic_array_safety_wit_47.
Axiom proof_of_magic_array_safety_wit_48 : magic_array_safety_wit_48.
Axiom proof_of_magic_array_safety_wit_49 : magic_array_safety_wit_49.
Axiom proof_of_magic_array_safety_wit_50 : magic_array_safety_wit_50.
Axiom proof_of_magic_array_safety_wit_51 : magic_array_safety_wit_51.
Axiom proof_of_magic_array_safety_wit_52 : magic_array_safety_wit_52.
Axiom proof_of_magic_array_safety_wit_53 : magic_array_safety_wit_53.
Axiom proof_of_magic_array_safety_wit_54 : magic_array_safety_wit_54.
Axiom proof_of_magic_array_safety_wit_55 : magic_array_safety_wit_55.
Axiom proof_of_magic_array_safety_wit_56 : magic_array_safety_wit_56.
Axiom proof_of_magic_array_safety_wit_57 : magic_array_safety_wit_57.
Axiom proof_of_magic_array_safety_wit_58 : magic_array_safety_wit_58.
Axiom proof_of_magic_array_safety_wit_59 : magic_array_safety_wit_59.
Axiom proof_of_magic_array_safety_wit_60 : magic_array_safety_wit_60.
Axiom proof_of_magic_array_safety_wit_61 : magic_array_safety_wit_61.
Axiom proof_of_magic_array_safety_wit_62 : magic_array_safety_wit_62.
Axiom proof_of_magic_array_safety_wit_63 : magic_array_safety_wit_63.
Axiom proof_of_magic_array_safety_wit_64 : magic_array_safety_wit_64.
Axiom proof_of_magic_array_safety_wit_65 : magic_array_safety_wit_65.
Axiom proof_of_magic_array_safety_wit_66 : magic_array_safety_wit_66.
Axiom proof_of_magic_array_safety_wit_67 : magic_array_safety_wit_67.
Axiom proof_of_magic_array_safety_wit_68 : magic_array_safety_wit_68.
Axiom proof_of_magic_array_safety_wit_69 : magic_array_safety_wit_69.
Axiom proof_of_magic_array_safety_wit_70 : magic_array_safety_wit_70.
Axiom proof_of_magic_array_safety_wit_71 : magic_array_safety_wit_71.
Axiom proof_of_magic_array_safety_wit_72 : magic_array_safety_wit_72.
Axiom proof_of_magic_array_safety_wit_73 : magic_array_safety_wit_73.
Axiom proof_of_magic_array_safety_wit_74 : magic_array_safety_wit_74.
Axiom proof_of_magic_array_safety_wit_75 : magic_array_safety_wit_75.
Axiom proof_of_magic_array_safety_wit_76 : magic_array_safety_wit_76.
Axiom proof_of_magic_array_safety_wit_77 : magic_array_safety_wit_77.
Axiom proof_of_magic_array_safety_wit_78 : magic_array_safety_wit_78.
Axiom proof_of_magic_array_safety_wit_79 : magic_array_safety_wit_79.
Axiom proof_of_magic_array_safety_wit_80 : magic_array_safety_wit_80.
Axiom proof_of_magic_array_entail_wit_1 : magic_array_entail_wit_1.
Axiom proof_of_magic_array_entail_wit_2 : magic_array_entail_wit_2.
Axiom proof_of_magic_array_entail_wit_3 : magic_array_entail_wit_3.
Axiom proof_of_magic_array_entail_wit_4 : magic_array_entail_wit_4.
Axiom proof_of_magic_array_entail_wit_5 : magic_array_entail_wit_5.
Axiom proof_of_magic_array_entail_wit_6 : magic_array_entail_wit_6.
Axiom proof_of_magic_array_entail_wit_7_1 : magic_array_entail_wit_7_1.
Axiom proof_of_magic_array_entail_wit_7_2 : magic_array_entail_wit_7_2.
Axiom proof_of_magic_array_entail_wit_8 : magic_array_entail_wit_8.
Axiom proof_of_magic_array_entail_wit_9 : magic_array_entail_wit_9.
Axiom proof_of_magic_array_entail_wit_10 : magic_array_entail_wit_10.
Axiom proof_of_magic_array_entail_wit_11 : magic_array_entail_wit_11.
Axiom proof_of_magic_array_return_wit_1 : magic_array_return_wit_1.
Axiom proof_of_magic_array_return_wit_2 : magic_array_return_wit_2.
Axiom proof_of_magic_array_partial_solve_wit_1 : magic_array_partial_solve_wit_1.
Axiom proof_of_magic_array_partial_solve_wit_2 : magic_array_partial_solve_wit_2.
Axiom proof_of_magic_array_partial_solve_wit_3 : magic_array_partial_solve_wit_3.
Axiom proof_of_magic_array_partial_solve_wit_4 : magic_array_partial_solve_wit_4.
Axiom proof_of_magic_array_partial_solve_wit_5 : magic_array_partial_solve_wit_5.
Axiom proof_of_magic_array_partial_solve_wit_6 : magic_array_partial_solve_wit_6.
Axiom proof_of_magic_array_partial_solve_wit_7 : magic_array_partial_solve_wit_7.
Axiom proof_of_magic_array_partial_solve_wit_8 : magic_array_partial_solve_wit_8.
Axiom proof_of_magic_array_partial_solve_wit_9 : magic_array_partial_solve_wit_9.
Axiom proof_of_magic_array_partial_solve_wit_10 : magic_array_partial_solve_wit_10.
Axiom proof_of_magic_array_partial_solve_wit_11 : magic_array_partial_solve_wit_11.
Axiom proof_of_magic_array_partial_solve_wit_12 : magic_array_partial_solve_wit_12.
Axiom proof_of_magic_array_partial_solve_wit_13 : magic_array_partial_solve_wit_13.
Axiom proof_of_magic_array_partial_solve_wit_14 : magic_array_partial_solve_wit_14.
Axiom proof_of_magic_array_partial_solve_wit_15 : magic_array_partial_solve_wit_15.
Axiom proof_of_magic_array_partial_solve_wit_16 : magic_array_partial_solve_wit_16.
Axiom proof_of_magic_array_partial_solve_wit_17 : magic_array_partial_solve_wit_17.
Axiom proof_of_magic_array_partial_solve_wit_18 : magic_array_partial_solve_wit_18.
Axiom proof_of_magic_array_partial_solve_wit_19 : magic_array_partial_solve_wit_19.
Axiom proof_of_magic_array_partial_solve_wit_20 : magic_array_partial_solve_wit_20.
Axiom proof_of_magic_array_partial_solve_wit_21 : magic_array_partial_solve_wit_21.
Axiom proof_of_magic_array_partial_solve_wit_22 : magic_array_partial_solve_wit_22.
Axiom proof_of_magic_array_partial_solve_wit_23 : magic_array_partial_solve_wit_23.
Axiom proof_of_magic_array_partial_solve_wit_24 : magic_array_partial_solve_wit_24.

End VC_Correct.
