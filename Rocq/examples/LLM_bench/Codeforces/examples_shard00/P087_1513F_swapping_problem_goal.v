From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P087_1513F_swapping_problem_c_program.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P087_1513F_swapping_problem_c_program_spec.
Import P087_1513F_swapping_problem_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.
Local Open Scope sac_scope.

(*----- Function overlap -----*)

Definition overlap_safety_wit_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (na = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 <= na)) (PreH5 : (na <= 200000)) (PreH6 : (0 <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left )) (PreH9 : (SegmentsBounded right )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition overlap_safety_wit_2 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (nb = 0)) (PreH2 : (na <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 <= na)) (PreH6 : (na <= 200000)) (PreH7 : (0 <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left )) (PreH10 : (SegmentsBounded right )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition overlap_safety_wit_3 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH3 : (Permutation right sorted )) (PreH4 : (SegmentsBounded sorted )) (PreH5 : (SegmentsSortedByLeft sorted )) (PreH6 : (nb <> 0)) (PreH7 : (na <> 0)) (PreH8 : (na = ((@Zlength (Z * Z)) (left)))) (PreH9 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH10 : (0 <= na)) (PreH11 : (na <= 200000)) (PreH12 : (0 <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left )) (PreH15 : (SegmentsBounded right )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval nb )
  **  ((( &( "pref" ) )) # Ptr  |-> retval)
  **  (SegArray.full b nb sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition overlap_safety_wit_4 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (((pref + (i * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) prefix 0))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_5 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (((pref + (i * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) prefix 0))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_6 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref i prefix )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_7 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref i prefix )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_8 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) <= ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_9 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) <= ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_10 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition overlap_safety_wit_11 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <> 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref i prefix )
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition overlap_safety_wit_12 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <> 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref i prefix )
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_13 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_14 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref i prefix )
  **  (IntArray.undef_full (pref + (i * sizeof(INT))) (nb - i ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition overlap_safety_wit_15 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref i prefix )
  **  (IntArray.undef_full (pref + (i * sizeof(INT))) (nb - i ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition overlap_safety_wit_16 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z) (pref: Z)  (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  ((( &( "lo" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition overlap_safety_wit_17 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  ((( &( "md" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ (((lo + hi ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition overlap_safety_wit_18 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  ((( &( "md" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ ((lo + hi ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + hi )) ”
.

Definition overlap_safety_wit_19 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  ((( &( "md" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition overlap_safety_wit_20 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (md: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@fst Z Z) ((Znth md sorted inhabitant))) <= ((@fst Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "md" ) )) # Int  |-> md)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b md ((@sublist (Z * Z)) (0) (md) (sorted)) )
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth md sorted inhabitant))))
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth md sorted inhabitant))))
  **  (SegArray.full (b + ((md + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - md ) - 1 ) ((@sublist (Z * Z)) ((md + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ ((md + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (md + 1 )) ”
.

Definition overlap_safety_wit_21 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (md: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@fst Z Z) ((Znth md sorted inhabitant))) <= ((@fst Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "md" ) )) # Int  |-> md)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b md ((@sublist (Z * Z)) (0) (md) (sorted)) )
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth md sorted inhabitant))))
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth md sorted inhabitant))))
  **  (SegArray.full (b + ((md + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - md ) - 1 ) ((@sublist (Z * Z)) ((md + 1 )) (nb) (sorted)) )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_22 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((lo - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo - 1 )) ”
.

Definition overlap_safety_wit_23 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (na = ((@Zlength (Z * Z)) (left)))) (PreH2 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH3 : (0 < na)) (PreH4 : (na <= 200000)) (PreH5 : (0 < nb)) (PreH6 : (nb <= 200000)) (PreH7 : (0 <= i)) (PreH8 : (i < na)) (PreH9 : (0 <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : (0 <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH15 : (((@Zlength Z) (prefix)) = nb)) (PreH16 : (SegmentsBounded left )) (PreH17 : (Permutation right sorted )) (PreH18 : (SegmentsBounded sorted )) (PreH19 : (SegmentsSortedByLeft sorted )) (PreH20 : (PrefixRightMaxima sorted prefix nb )) (PreH21 : (DirectedOverlapMaximumPrefix left right i best )) (PreH22 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH23 : (lo <> 0)),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ ((lo - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo - 1 )) ”
.

Definition overlap_safety_wit_24 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (na = ((@Zlength (Z * Z)) (left)))) (PreH2 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH3 : (0 < na)) (PreH4 : (na <= 200000)) (PreH5 : (0 < nb)) (PreH6 : (nb <= 200000)) (PreH7 : (0 <= i)) (PreH8 : (i < na)) (PreH9 : (0 <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : (0 <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH15 : (((@Zlength Z) (prefix)) = nb)) (PreH16 : (SegmentsBounded left )) (PreH17 : (Permutation right sorted )) (PreH18 : (SegmentsBounded sorted )) (PreH19 : (SegmentsSortedByLeft sorted )) (PreH20 : (PrefixRightMaxima sorted prefix nb )) (PreH21 : (DirectedOverlapMaximumPrefix left right i best )) (PreH22 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH23 : (lo <> 0)),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_25 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_26 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> (Znth (lo - 1 ) prefix 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> (Znth (lo - 1 ) prefix 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
).

Definition overlap_safety_wit_26_split_goal_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> (Znth (lo - 1 ) prefix 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= INT_MAX) ”
.

Definition overlap_safety_wit_26_split_goal_2 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> (Znth (lo - 1 ) prefix 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT_MIN) <= ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
.

Definition overlap_safety_wit_27 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
).

Definition overlap_safety_wit_27_split_goal_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= INT_MAX) ”
.

Definition overlap_safety_wit_27_split_goal_2 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "x" ) )) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((INT_MIN) <= (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
.

Definition overlap_safety_wit_28 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ))
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_29 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ))
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_30 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ))
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_31 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ))
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_32 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_33 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_34 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_35 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_safety_wit_36 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (na = ((@Zlength (Z * Z)) (left)))) (PreH2 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH3 : (0 < na)) (PreH4 : (na <= 200000)) (PreH5 : (0 < nb)) (PreH6 : (nb <= 200000)) (PreH7 : (0 <= i)) (PreH8 : (i < na)) (PreH9 : (0 <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : (0 <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH15 : (((@Zlength Z) (prefix)) = nb)) (PreH16 : (SegmentsBounded left )) (PreH17 : (Permutation right sorted )) (PreH18 : (SegmentsBounded sorted )) (PreH19 : (SegmentsSortedByLeft sorted )) (PreH20 : (PrefixRightMaxima sorted prefix nb )) (PreH21 : (DirectedOverlapMaximumPrefix left right i best )) (PreH22 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH23 : (lo = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition overlap_safety_wit_37 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (na = ((@Zlength (Z * Z)) (left)))) (PreH2 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH3 : (0 < na)) (PreH4 : (na <= 200000)) (PreH5 : (0 < nb)) (PreH6 : (nb <= 200000)) (PreH7 : (0 <= i)) (PreH8 : (i < na)) (PreH9 : (0 <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : (0 <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH15 : (((@Zlength Z) (prefix)) = nb)) (PreH16 : (SegmentsBounded left )) (PreH17 : (Permutation right sorted )) (PreH18 : (SegmentsBounded sorted )) (PreH19 : (SegmentsSortedByLeft sorted )) (PreH20 : (PrefixRightMaxima sorted prefix nb )) (PreH21 : (DirectedOverlapMaximumPrefix left right i best )) (PreH22 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH23 : (lo = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  ((( &( "pref" ) )) # Ptr  |-> pref)
  **  (IntArray.full pref nb prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition overlap_entail_wit_1 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH3 : (Permutation right sorted )) (PreH4 : (SegmentsBounded sorted )) (PreH5 : (SegmentsSortedByLeft sorted )) (PreH6 : (nb <> 0)) (PreH7 : (na <> 0)) (PreH8 : (na = ((@Zlength (Z * Z)) (left)))) (PreH9 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH10 : (0 <= na)) (PreH11 : (na <= 200000)) (PreH12 : (0 <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left )) (PreH15 : (SegmentsBounded right )),
  (IntArray.undef_full retval nb )
  **  (SegArray.full b nb sorted )
  **  (SegArray.full a na left )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nb) ”
  &&  “ (((@Zlength Z) (prefix)) = 0) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix 0 ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full retval 0 prefix )
  **  (IntArray.undef_full (retval + (0 * sizeof(INT))) (nb - 0 ) )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH3 : (Permutation right sorted )) (PreH4 : (SegmentsBounded sorted )) (PreH5 : (SegmentsSortedByLeft sorted )) (PreH6 : (nb <> 0)) (PreH7 : (na <> 0)) (PreH8 : (na = ((@Zlength (Z * Z)) (left)))) (PreH9 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH10 : (0 <= na)) (PreH11 : (na <= 200000)) (PreH12 : (0 <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left )) (PreH15 : (SegmentsBounded right )),
  (IntArray.undef_full retval nb )
  **  (SegArray.full b nb sorted )
  **  (SegArray.full a na left )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nb) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 (@nil Z) 0 ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.undef_full (retval + (0 * sizeof(INT))) (nb - 0 ) )
).

Definition overlap_entail_wit_2 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nb)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref i prefix )
  **  (IntArray.undef_full (pref + (i * sizeof(INT))) (nb - i ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = i) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 i ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted_2)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted_2 inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted_2 inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted_2)) )
  **  (IntArray.full pref i prefix_2 )
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < nb)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.undef_full (pref + (i * sizeof(INT))) (nb - i ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (x: Z) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < nb) ”
  &&  “ (((@Zlength Z) (prefix)) = i) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix i ) ”
  &&  (((pref + (i * sizeof(INT)))) # Int  |-> x)
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted_2)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted_2 inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted_2 inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted_2)) )
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
).

Definition overlap_entail_wit_3_1 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) prefix 0))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1 ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref (i + 1 ) prefix_2 )
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) (nb - (i + 1 ) ) )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) <= INT_MAX)) (PreH2 : (((@snd Z Z) ((Znth i sorted inhabitant))) <= INT_MAX)) (PreH3 : (((@fst Z Z) ((Znth i sorted inhabitant))) <= INT_MAX)) (PreH4 : ((Znth (i - 1 ) prefix 0) >= INT_MIN)) (PreH5 : (((@snd Z Z) ((Znth i sorted inhabitant))) >= INT_MIN)) (PreH6 : (((@fst Z Z) ((Znth i sorted inhabitant))) >= INT_MIN)) (PreH7 : ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH8 : (i <> 0)) (PreH9 : (na = ((@Zlength (Z * Z)) (left)))) (PreH10 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH11 : (0 < na)) (PreH12 : (na <= 200000)) (PreH13 : (0 < nb)) (PreH14 : (nb <= 200000)) (PreH15 : (0 <= i)) (PreH16 : (i < nb)) (PreH17 : (((@Zlength Z) (prefix)) = i)) (PreH18 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH19 : (SegmentsBounded left )) (PreH20 : (Permutation right sorted )) (PreH21 : (SegmentsBounded sorted )) (PreH22 : (SegmentsSortedByLeft sorted )) (PreH23 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) prefix 0))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1 ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref (i + 1 ) prefix_2 )
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) (nb - (i + 1 ) ) )
).

Definition overlap_entail_wit_3_2 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (IntArray.full pref i prefix )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1 ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref (i + 1 ) prefix_2 )
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) (nb - (i + 1 ) ) )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth i sorted inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth i sorted inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i sorted inhabitant))) >= INT_MIN)) (PreH4 : (((@fst Z Z) ((Znth i sorted inhabitant))) >= INT_MIN)) (PreH5 : (i = 0)) (PreH6 : (na = ((@Zlength (Z * Z)) (left)))) (PreH7 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH8 : (0 < na)) (PreH9 : (na <= 200000)) (PreH10 : (0 < nb)) (PreH11 : (nb <= 200000)) (PreH12 : (0 <= i)) (PreH13 : (i < nb)) (PreH14 : (((@Zlength Z) (prefix)) = i)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (SegmentsBounded left )) (PreH17 : (Permutation right sorted )) (PreH18 : (SegmentsBounded sorted )) (PreH19 : (SegmentsSortedByLeft sorted )) (PreH20 : (PrefixRightMaxima sorted prefix i )),
  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (IntArray.full pref i prefix )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1 ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref (i + 1 ) prefix_2 )
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) (nb - (i + 1 ) ) )
).

Definition overlap_entail_wit_3_3 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) <= ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1 ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref (i + 1 ) prefix_2 )
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) (nb - (i + 1 ) ) )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth i sorted inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth i sorted inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i sorted inhabitant))) >= INT_MIN)) (PreH4 : (((@fst Z Z) ((Znth i sorted inhabitant))) >= INT_MIN)) (PreH5 : ((Znth (i - 1 ) prefix 0) <= ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH6 : (i <> 0)) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 < na)) (PreH10 : (na <= 200000)) (PreH11 : (0 < nb)) (PreH12 : (nb <= 200000)) (PreH13 : (0 <= i)) (PreH14 : (i < nb)) (PreH15 : (((@Zlength Z) (prefix)) = i)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (((pref + (i * sizeof(INT)))) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1 ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref (i + 1 ) prefix_2 )
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) (nb - (i + 1 ) ) )
).

Definition overlap_entail_wit_4 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref i prefix )
  **  (IntArray.undef_full (pref + (i * sizeof(INT))) (nb - i ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= na) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right 0 0 ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref i prefix )
  **  (IntArray.undef_full (pref + (i * sizeof(INT))) (nb - i ) )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= na) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right 0 0 ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
).

Definition overlap_entail_wit_5 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref nb prefix )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nb) ”
  &&  “ (nb <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) 0 nb ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  TT && emp 
|--
  “ (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) 0 nb ) ”
  &&  emp
).

Definition overlap_entail_wit_5_split_goal_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) 0 nb )
.

Definition overlap_entail_wit_6 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref nb prefix )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (((lo + hi ) ÷ 2 ) < hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) lo hi ) ”
  &&  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b ((lo + hi ) ÷ 2 ) ((@sublist (Z * Z)) (0) (((lo + hi ) ÷ 2 )) (sorted_2)) )
  **  ((&(((RE_const ((b + (((lo + hi ) ÷ 2 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth ((lo + hi ) ÷ 2 ) sorted_2 inhabitant))))
  **  ((&(((RE_const ((b + (((lo + hi ) ÷ 2 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth ((lo + hi ) ÷ 2 ) sorted_2 inhabitant))))
  **  (SegArray.full (b + ((((lo + hi ) ÷ 2 ) + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - ((lo + hi ) ÷ 2 ) ) - 1 ) ((@sublist (Z * Z)) ((((lo + hi ) ÷ 2 ) + 1 )) (nb) (sorted_2)) )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + hi ) ÷ 2 )) ”
  &&  “ (((lo + hi ) ÷ 2 ) < hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) lo hi ) ”
  &&  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b ((lo + hi ) ÷ 2 ) ((@sublist (Z * Z)) (0) (((lo + hi ) ÷ 2 )) (sorted_2)) )
  **  ((&(((RE_const ((b + (((lo + hi ) ÷ 2 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth ((lo + hi ) ÷ 2 ) sorted_2 inhabitant))))
  **  ((&(((RE_const ((b + (((lo + hi ) ÷ 2 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth ((lo + hi ) ÷ 2 ) sorted_2 inhabitant))))
  **  (SegArray.full (b + ((((lo + hi ) ÷ 2 ) + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - ((lo + hi ) ÷ 2 ) ) - 1 ) ((@sublist (Z * Z)) ((((lo + hi ) ÷ 2 ) + 1 )) (nb) (sorted_2)) )
).

Definition overlap_entail_wit_7_1 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (md: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@fst Z Z) ((Znth md sorted inhabitant))) <= ((@fst Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b md ((@sublist (Z * Z)) (0) (md) (sorted)) )
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth md sorted inhabitant))))
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth md sorted inhabitant))))
  **  (SegArray.full (b + ((md + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - md ) - 1 ) ((@sublist (Z * Z)) ((md + 1 )) (nb) (sorted)) )
  **  (IntArray.full pref nb prefix )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= (md + 1 )) ”
  &&  “ ((md + 1 ) <= hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) (md + 1 ) hi ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (md: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth md sorted inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth md sorted inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH4 : (((@fst Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH5 : (((@snd Z Z) ((Znth md sorted inhabitant))) >= INT_MIN)) (PreH6 : (((@fst Z Z) ((Znth md sorted inhabitant))) >= INT_MIN)) (PreH7 : (((@snd Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH8 : (((@fst Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH9 : (((@fst Z Z) ((Znth md sorted inhabitant))) <= ((@fst Z Z) ((Znth i left inhabitant))))) (PreH10 : (na = ((@Zlength (Z * Z)) (left)))) (PreH11 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH12 : (0 < na)) (PreH13 : (na <= 200000)) (PreH14 : (0 < nb)) (PreH15 : (nb <= 200000)) (PreH16 : (0 <= i)) (PreH17 : (i < na)) (PreH18 : (0 <= lo)) (PreH19 : (lo <= md)) (PreH20 : (md < hi)) (PreH21 : (hi <= nb)) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH25 : (((@Zlength Z) (prefix)) = nb)) (PreH26 : (SegmentsBounded left )) (PreH27 : (Permutation right sorted )) (PreH28 : (SegmentsBounded sorted )) (PreH29 : (SegmentsSortedByLeft sorted )) (PreH30 : (PrefixRightMaxima sorted prefix nb )) (PreH31 : (DirectedOverlapMaximumPrefix left right i best )) (PreH32 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b md ((@sublist (Z * Z)) (0) (md) (sorted)) )
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth md sorted inhabitant))))
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth md sorted inhabitant))))
  **  (SegArray.full (b + ((md + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - md ) - 1 ) ((@sublist (Z * Z)) ((md + 1 )) (nb) (sorted)) )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= (md + 1 )) ”
  &&  “ ((md + 1 ) <= hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) (md + 1 ) hi ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_entail_wit_7_2 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (md: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@fst Z Z) ((Znth md sorted inhabitant))) > ((@fst Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b md ((@sublist (Z * Z)) (0) (md) (sorted)) )
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth md sorted inhabitant))))
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth md sorted inhabitant))))
  **  (SegArray.full (b + ((md + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - md ) - 1 ) ((@sublist (Z * Z)) ((md + 1 )) (nb) (sorted)) )
  **  (IntArray.full pref nb prefix )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= md) ”
  &&  “ (md <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) lo md ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (md: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth md sorted inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth md sorted inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH4 : (((@fst Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH5 : (((@snd Z Z) ((Znth md sorted inhabitant))) >= INT_MIN)) (PreH6 : (((@fst Z Z) ((Znth md sorted inhabitant))) >= INT_MIN)) (PreH7 : (((@snd Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH8 : (((@fst Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH9 : (((@fst Z Z) ((Znth md sorted inhabitant))) > ((@fst Z Z) ((Znth i left inhabitant))))) (PreH10 : (na = ((@Zlength (Z * Z)) (left)))) (PreH11 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH12 : (0 < na)) (PreH13 : (na <= 200000)) (PreH14 : (0 < nb)) (PreH15 : (nb <= 200000)) (PreH16 : (0 <= i)) (PreH17 : (i < na)) (PreH18 : (0 <= lo)) (PreH19 : (lo <= md)) (PreH20 : (md < hi)) (PreH21 : (hi <= nb)) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH25 : (((@Zlength Z) (prefix)) = nb)) (PreH26 : (SegmentsBounded left )) (PreH27 : (Permutation right sorted )) (PreH28 : (SegmentsBounded sorted )) (PreH29 : (SegmentsSortedByLeft sorted )) (PreH30 : (PrefixRightMaxima sorted prefix nb )) (PreH31 : (DirectedOverlapMaximumPrefix left right i best )) (PreH32 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b md ((@sublist (Z * Z)) (0) (md) (sorted)) )
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth md sorted inhabitant))))
  **  ((&(((RE_const ((b + (md * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth md sorted inhabitant))))
  **  (SegArray.full (b + ((md + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - md ) - 1 ) ((@sublist (Z * Z)) ((md + 1 )) (nb) (sorted)) )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= md) ”
  &&  “ (md <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) lo md ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_entail_wit_8 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (lo >= hi)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref nb prefix )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo = hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) lo hi ) ”
  &&  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (lo >= hi)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo = hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted_2 ((@fst Z Z) ((Znth i left inhabitant))) lo hi ) ”
  &&  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_entail_wit_9_1 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
  &&  “ (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH4 : (((@fst Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH5 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH6 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 < na)) (PreH10 : (na <= 200000)) (PreH11 : (0 < nb)) (PreH12 : (nb <= 200000)) (PreH13 : (0 <= i)) (PreH14 : (i < na)) (PreH15 : (0 <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH21 : (((@Zlength Z) (prefix)) = nb)) (PreH22 : (SegmentsBounded left )) (PreH23 : (Permutation right sorted )) (PreH24 : (SegmentsBounded sorted )) (PreH25 : (SegmentsSortedByLeft sorted )) (PreH26 : (PrefixRightMaxima sorted prefix nb )) (PreH27 : (DirectedOverlapMaximumPrefix left right i best )) (PreH28 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH29 : (lo <> 0)),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
  &&  “ (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) ((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_entail_wit_9_2 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
  &&  “ ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH4 : (((@fst Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH5 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) > best)) (PreH6 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 < na)) (PreH10 : (na <= 200000)) (PreH11 : (0 < nb)) (PreH12 : (nb <= 200000)) (PreH13 : (0 <= i)) (PreH14 : (i < na)) (PreH15 : (0 <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH21 : (((@Zlength Z) (prefix)) = nb)) (PreH22 : (SegmentsBounded left )) (PreH23 : (Permutation right sorted )) (PreH24 : (SegmentsBounded sorted )) (PreH25 : (SegmentsSortedByLeft sorted )) (PreH26 : (PrefixRightMaxima sorted prefix nb )) (PreH27 : (DirectedOverlapMaximumPrefix left right i best )) (PreH28 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH29 : (lo <> 0)),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) )) ”
  &&  “ ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) (((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_entail_wit_9_3 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) best ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH4 : (((@fst Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH5 : (((Znth (lo - 1 ) prefix 0) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH6 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 < na)) (PreH10 : (na <= 200000)) (PreH11 : (0 < nb)) (PreH12 : (nb <= 200000)) (PreH13 : (0 <= i)) (PreH14 : (i < na)) (PreH15 : (0 <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH21 : (((@Zlength Z) (prefix)) = nb)) (PreH22 : (SegmentsBounded left )) (PreH23 : (Permutation right sorted )) (PreH24 : (SegmentsBounded sorted )) (PreH25 : (SegmentsSortedByLeft sorted )) (PreH26 : (PrefixRightMaxima sorted prefix nb )) (PreH27 : (DirectedOverlapMaximumPrefix left right i best )) (PreH28 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH29 : (lo <> 0)),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) best ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_entail_wit_9_4 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH2 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < na)) (PreH11 : (0 <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : (0 <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH17 : (((@Zlength Z) (prefix)) = nb)) (PreH18 : (SegmentsBounded left )) (PreH19 : (Permutation right sorted )) (PreH20 : (SegmentsBounded sorted )) (PreH21 : (SegmentsSortedByLeft sorted )) (PreH22 : (PrefixRightMaxima sorted prefix nb )) (PreH23 : (DirectedOverlapMaximumPrefix left right i best )) (PreH24 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH25 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) best ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH4 : (((@fst Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH5 : ((((@snd Z Z) ((Znth i left inhabitant))) - ((@fst Z Z) ((Znth i left inhabitant))) ) <= best)) (PreH6 : ((Znth (lo - 1 ) prefix 0) >= ((@snd Z Z) ((Znth i left inhabitant))))) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 < na)) (PreH10 : (na <= 200000)) (PreH11 : (0 < nb)) (PreH12 : (nb <= 200000)) (PreH13 : (0 <= i)) (PreH14 : (i < na)) (PreH15 : (0 <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : (0 <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH21 : (((@Zlength Z) (prefix)) = nb)) (PreH22 : (SegmentsBounded left )) (PreH23 : (Permutation right sorted )) (PreH24 : (SegmentsBounded sorted )) (PreH25 : (SegmentsSortedByLeft sorted )) (PreH26 : (PrefixRightMaxima sorted prefix nb )) (PreH27 : (DirectedOverlapMaximumPrefix left right i best )) (PreH28 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH29 : (lo <> 0)),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) best ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_entail_wit_9_5 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (na = ((@Zlength (Z * Z)) (left)))) (PreH2 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH3 : (0 < na)) (PreH4 : (na <= 200000)) (PreH5 : (0 < nb)) (PreH6 : (nb <= 200000)) (PreH7 : (0 <= i)) (PreH8 : (i < na)) (PreH9 : (0 <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : (0 <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH15 : (((@Zlength Z) (prefix)) = nb)) (PreH16 : (SegmentsBounded left )) (PreH17 : (Permutation right sorted )) (PreH18 : (SegmentsBounded sorted )) (PreH19 : (SegmentsSortedByLeft sorted )) (PreH20 : (PrefixRightMaxima sorted prefix nb )) (PreH21 : (DirectedOverlapMaximumPrefix left right i best )) (PreH22 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH23 : (lo = 0)),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref nb prefix )
|--
  EX (sorted_2: (@list (Z * Z)))  (prefix_2: (@list Z)) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix_2)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix_2 nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) best ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
  **  (IntArray.full pref nb prefix_2 )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (((@snd Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH2 : (((@fst Z Z) ((Znth i left inhabitant))) <= INT_MAX)) (PreH3 : (((@snd Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH4 : (((@fst Z Z) ((Znth i left inhabitant))) >= INT_MIN)) (PreH5 : (na = ((@Zlength (Z * Z)) (left)))) (PreH6 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH7 : (0 < na)) (PreH8 : (na <= 200000)) (PreH9 : (0 < nb)) (PreH10 : (nb <= 200000)) (PreH11 : (0 <= i)) (PreH12 : (i < na)) (PreH13 : (0 <= lo)) (PreH14 : (lo = hi)) (PreH15 : (hi <= nb)) (PreH16 : (0 <= best)) (PreH17 : (best <= 1000000000)) (PreH18 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH19 : (((@Zlength Z) (prefix)) = nb)) (PreH20 : (SegmentsBounded left )) (PreH21 : (Permutation right sorted )) (PreH22 : (SegmentsBounded sorted )) (PreH23 : (SegmentsSortedByLeft sorted )) (PreH24 : (PrefixRightMaxima sorted prefix nb )) (PreH25 : (DirectedOverlapMaximumPrefix left right i best )) (PreH26 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH27 : (lo = 0)),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  EX (sorted_2: (@list (Z * Z))) ,
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= na) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted_2 ) ”
  &&  “ (SegmentsBounded sorted_2 ) ”
  &&  “ (SegmentsSortedByLeft sorted_2 ) ”
  &&  “ (PrefixRightMaxima sorted_2 prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right (i + 1 ) best ) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb sorted_2 )
).

Definition overlap_return_wit_1 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
|--
  EX (right_after: (@list (Z * Z))) ,
  “ (((@Zlength (Z * Z)) (right_after)) = nb) ”
  &&  “ (Permutation right right_after ) ”
  &&  “ (SegmentsBounded right_after ) ”
  &&  “ (DirectedOverlapMaximum left right best ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb right_after )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right best ) ”
  &&  emp
).

Definition overlap_return_wit_1_split_goal_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z)  (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  (DirectedOverlapMaximum left right best )
.

Definition overlap_return_wit_2 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (na = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 <= na)) (PreH5 : (na <= 200000)) (PreH6 : (0 <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left )) (PreH9 : (SegmentsBounded right )),
  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  EX (right_after: (@list (Z * Z))) ,
  “ (((@Zlength (Z * Z)) (right_after)) = nb) ”
  &&  “ (Permutation right right_after ) ”
  &&  “ (SegmentsBounded right_after ) ”
  &&  “ (DirectedOverlapMaximum left right 0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb right_after )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z)  (PreH1 : (na = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 <= na)) (PreH5 : (na <= 200000)) (PreH6 : (0 <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left )) (PreH9 : (SegmentsBounded right )),
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right 0 ) ”
  &&  “ (Permutation right right ) ”
  &&  emp
).

Definition overlap_return_wit_2_split_goal_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z)  (PreH1 : (na = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 <= na)) (PreH5 : (na <= 200000)) (PreH6 : (0 <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left )) (PreH9 : (SegmentsBounded right )),
  (DirectedOverlapMaximum left right 0 )
.

Definition overlap_return_wit_2_split_goal_2 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z)  (PreH1 : (na = 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 <= na)) (PreH5 : (na <= 200000)) (PreH6 : (0 <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left )) (PreH9 : (SegmentsBounded right )),
  (Permutation right right )
.

Definition overlap_return_wit_3 :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (nb = 0)) (PreH2 : (na <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 <= na)) (PreH6 : (na <= 200000)) (PreH7 : (0 <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left )) (PreH10 : (SegmentsBounded right )),
  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  EX (right_after: (@list (Z * Z))) ,
  “ (((@Zlength (Z * Z)) (right_after)) = nb) ”
  &&  “ (Permutation right right_after ) ”
  &&  “ (SegmentsBounded right_after ) ”
  &&  “ (DirectedOverlapMaximum left right 0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  (SegArray.full a na left )
  **  (SegArray.full b nb right_after )
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z)  (PreH1 : (nb = 0)) (PreH2 : (na <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 <= na)) (PreH6 : (na <= 200000)) (PreH7 : (0 <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left )) (PreH10 : (SegmentsBounded right )),
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right 0 ) ”
  &&  “ (Permutation right right ) ”
  &&  emp
).

Definition overlap_return_wit_3_split_goal_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z)  (PreH1 : (nb = 0)) (PreH2 : (na <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 <= na)) (PreH6 : (na <= 200000)) (PreH7 : (0 <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left )) (PreH10 : (SegmentsBounded right )),
  (DirectedOverlapMaximum left right 0 )
.

Definition overlap_return_wit_3_split_goal_2 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (na: Z) (nb: Z)  (PreH1 : (nb = 0)) (PreH2 : (na <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 <= na)) (PreH6 : (na <= 200000)) (PreH7 : (0 <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left )) (PreH10 : (SegmentsBounded right )),
  (Permutation right right )
.

Definition overlap_partial_solve_wit_1_pure :=
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (nb <> 0)) (PreH2 : (na <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 <= na)) (PreH6 : (na <= 200000)) (PreH7 : (0 <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left )) (PreH10 : (SegmentsBounded right )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  “ (SegmentAllocationSize sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) 1 ) ”
) \/
(
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (nb <= INT_MAX)) (PreH2 : (na <= INT_MAX)) (PreH3 : (nb >= INT_MIN)) (PreH4 : (na >= INT_MIN)) (PreH5 : (nb <> 0)) (PreH6 : (na <> 0)) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 <= na)) (PreH10 : (na <= 200000)) (PreH11 : (0 <= nb)) (PreH12 : (nb <= 200000)) (PreH13 : (SegmentsBounded left )) (PreH14 : (SegmentsBounded right )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  “ (SegmentAllocationSize sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) 1 ) ”
).

Definition overlap_partial_solve_wit_1_pure_split_goal_1 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (nb <= INT_MAX)) (PreH2 : (na <= INT_MAX)) (PreH3 : (nb >= INT_MIN)) (PreH4 : (na >= INT_MIN)) (PreH5 : (nb <> 0)) (PreH6 : (na <> 0)) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 <= na)) (PreH10 : (na <= 200000)) (PreH11 : (0 <= nb)) (PreH12 : (nb <= 200000)) (PreH13 : (SegmentsBounded left )) (PreH14 : (SegmentsBounded right )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  “ (SegmentAllocationSize sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) 1 ) ”
.

Definition overlap_partial_solve_wit_1_aux :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z)  (PreH1 : (nb <> 0)) (PreH2 : (na <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 <= na)) (PreH6 : (na <= 200000)) (PreH7 : (0 <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left )) (PreH10 : (SegmentsBounded right )),
  (SegArray.full a na left )
  **  (SegArray.full b nb right )
|--
  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (SegmentAllocationSize sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) 1 ) ”
  &&  “ (SegmentsBounded right ) ”
  &&  “ (nb <> 0) ”
  &&  “ (na <> 0) ”
  &&  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 <= na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 <= nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (SegmentsBounded right ) ”
  &&  (SegArray.full b nb right )
  **  (SegArray.full a na left )
.

Definition overlap_partial_solve_wit_1 := overlap_partial_solve_wit_1_pure -> overlap_partial_solve_wit_1_aux.

Definition overlap_partial_solve_wit_2 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z)))  (PreH1 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH2 : (Permutation right sorted )) (PreH3 : (SegmentsBounded sorted )) (PreH4 : (SegmentsSortedByLeft sorted )) (PreH5 : (nb <> 0)) (PreH6 : (na <> 0)) (PreH7 : (na = ((@Zlength (Z * Z)) (left)))) (PreH8 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH9 : (0 <= na)) (PreH10 : (na <= 200000)) (PreH11 : (0 <= nb)) (PreH12 : (nb <= 200000)) (PreH13 : (SegmentsBounded left )) (PreH14 : (SegmentsBounded right )),
  (SegArray.full b nb sorted )
  **  (SegArray.full a na left )
|--
  “ (0 <= nb) ”
  &&  “ ((nb * sizeof(INT) ) = (nb * sizeof(INT) )) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = nb) ”
  &&  “ (Permutation right sorted ) ”
  &&  “ (SegmentsBounded sorted ) ”
  &&  “ (SegmentsSortedByLeft sorted ) ”
  &&  “ (nb <> 0) ”
  &&  “ (na <> 0) ”
  &&  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 <= na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 <= nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (SegmentsBounded right ) ”
  &&  (SegArray.full b nb sorted )
  **  (SegArray.full a na left )
.

Definition overlap_partial_solve_wit_3 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (i <> 0)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Z) (prefix)) = i)) (PreH11 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left )) (PreH13 : (Permutation right sorted )) (PreH14 : (SegmentsBounded sorted )) (PreH15 : (SegmentsSortedByLeft sorted )) (PreH16 : (PrefixRightMaxima sorted prefix i )),
  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (IntArray.full pref i prefix )
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ (i <> 0) ”
  &&  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < nb) ”
  &&  “ (((@Zlength Z) (prefix)) = i) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted ) ”
  &&  “ (SegmentsBounded sorted ) ”
  &&  “ (SegmentsSortedByLeft sorted ) ”
  &&  “ (PrefixRightMaxima sorted prefix i ) ”
  &&  (((pref + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) prefix 0))
  **  (IntArray.missing_i pref (i - 1 ) 0 i prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
.

Definition overlap_partial_solve_wit_4 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant))))) (PreH2 : (i <> 0)) (PreH3 : (na = ((@Zlength (Z * Z)) (left)))) (PreH4 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH5 : (0 < na)) (PreH6 : (na <= 200000)) (PreH7 : (0 < nb)) (PreH8 : (nb <= 200000)) (PreH9 : (0 <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Z) (prefix)) = i)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left )) (PreH14 : (Permutation right sorted )) (PreH15 : (SegmentsBounded sorted )) (PreH16 : (SegmentsSortedByLeft sorted )) (PreH17 : (PrefixRightMaxima sorted prefix i )),
  (IntArray.full pref i prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
|--
  “ ((Znth (i - 1 ) prefix 0) > ((@snd Z Z) ((Znth i sorted inhabitant)))) ”
  &&  “ (i <> 0) ”
  &&  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < nb) ”
  &&  “ (((@Zlength Z) (prefix)) = i) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted ) ”
  &&  “ (SegmentsBounded sorted ) ”
  &&  “ (SegmentsSortedByLeft sorted ) ”
  &&  “ (PrefixRightMaxima sorted prefix i ) ”
  &&  (((pref + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) prefix 0))
  **  (IntArray.missing_i pref (i - 1 ) 0 i prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b i ((@sublist (Z * Z)) (0) (i) (sorted)) )
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i sorted inhabitant))))
  **  ((&(((RE_const ((b + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i sorted inhabitant))))
  **  (SegArray.full (b + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((nb - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (nb) (sorted)) )
  **  (((pref + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_full (pref + ((i + 1 ) * sizeof(INT))) ((nb - i ) - 1 ) )
.

Definition overlap_partial_solve_wit_5 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : (na = ((@Zlength (Z * Z)) (left)))) (PreH2 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH3 : (0 < na)) (PreH4 : (na <= 200000)) (PreH5 : (0 < nb)) (PreH6 : (nb <= 200000)) (PreH7 : (0 <= i)) (PreH8 : (i < na)) (PreH9 : (0 <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : (0 <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH15 : (((@Zlength Z) (prefix)) = nb)) (PreH16 : (SegmentsBounded left )) (PreH17 : (Permutation right sorted )) (PreH18 : (SegmentsBounded sorted )) (PreH19 : (SegmentsSortedByLeft sorted )) (PreH20 : (PrefixRightMaxima sorted prefix nb )) (PreH21 : (DirectedOverlapMaximumPrefix left right i best )) (PreH22 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH23 : (lo <> 0)),
  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref nb prefix )
|--
  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo = hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted ) ”
  &&  “ (SegmentsBounded sorted ) ”
  &&  “ (SegmentsSortedByLeft sorted ) ”
  &&  “ (PrefixRightMaxima sorted prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi ) ”
  &&  “ (lo <> 0) ”
  &&  (((pref + ((lo - 1 ) * sizeof(INT)))) # Int  |-> (Znth (lo - 1 ) prefix 0))
  **  (IntArray.missing_i pref (lo - 1 ) 0 nb prefix )
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
.

Definition overlap_partial_solve_wit_6 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (lo: Z) (hi: Z) (best: Z) (pref: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant))))) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i < na)) (PreH10 : (0 <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : (0 <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH16 : (((@Zlength Z) (prefix)) = nb)) (PreH17 : (SegmentsBounded left )) (PreH18 : (Permutation right sorted )) (PreH19 : (SegmentsBounded sorted )) (PreH20 : (SegmentsSortedByLeft sorted )) (PreH21 : (PrefixRightMaxima sorted prefix nb )) (PreH22 : (DirectedOverlapMaximumPrefix left right i best )) (PreH23 : (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi )) (PreH24 : (lo <> 0)),
  (IntArray.full pref nb prefix )
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
|--
  “ ((Znth (lo - 1 ) prefix 0) < ((@snd Z Z) ((Znth i left inhabitant)))) ”
  &&  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < na) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo = hi) ”
  &&  “ (hi <= nb) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted ) ”
  &&  “ (SegmentsBounded sorted ) ”
  &&  “ (SegmentsSortedByLeft sorted ) ”
  &&  “ (PrefixRightMaxima sorted prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  “ (UpperBoundBracket sorted ((@fst Z Z) ((Znth i left inhabitant))) lo hi ) ”
  &&  “ (lo <> 0) ”
  &&  (((pref + ((lo - 1 ) * sizeof(INT)))) # Int  |-> (Znth (lo - 1 ) prefix 0))
  **  (IntArray.missing_i pref (lo - 1 ) 0 nb prefix )
  **  (SegArray.full a i ((@sublist (Z * Z)) (0) (i) (left)) )
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> ((@fst Z Z) ((Znth i left inhabitant))))
  **  ((&(((RE_const ((a + (i * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> ((@snd Z Z) ((Znth i left inhabitant))))
  **  (SegArray.full (a + ((i + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((na - i ) - 1 ) ((@sublist (Z * Z)) ((i + 1 )) (na) (left)) )
  **  (SegArray.full b nb sorted )
.

Definition overlap_partial_solve_wit_7 :=
forall (left: (@list (Z * Z))) (right: (@list (Z * Z))) (a: Z) (na: Z) (b: Z) (nb: Z) (sorted: (@list (Z * Z))) (prefix: (@list Z)) (i: Z) (best: Z) (pref: Z)  (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Z * Z)) (left)))) (PreH3 : (nb = ((@Zlength (Z * Z)) (right)))) (PreH4 : (0 < na)) (PreH5 : (na <= 200000)) (PreH6 : (0 < nb)) (PreH7 : (nb <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (0 <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = nb)) (PreH13 : (((@Zlength Z) (prefix)) = nb)) (PreH14 : (SegmentsBounded left )) (PreH15 : (Permutation right sorted )) (PreH16 : (SegmentsBounded sorted )) (PreH17 : (SegmentsSortedByLeft sorted )) (PreH18 : (PrefixRightMaxima sorted prefix nb )) (PreH19 : (DirectedOverlapMaximumPrefix left right i best )),
  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
  **  (IntArray.full pref nb prefix )
|--
  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (i >= na) ”
  &&  “ (na = ((@Zlength (Z * Z)) (left))) ”
  &&  “ (nb = ((@Zlength (Z * Z)) (right))) ”
  &&  “ (0 < na) ”
  &&  “ (na <= 200000) ”
  &&  “ (0 < nb) ”
  &&  “ (nb <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= na) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = nb) ”
  &&  “ (((@Zlength Z) (prefix)) = nb) ”
  &&  “ (SegmentsBounded left ) ”
  &&  “ (Permutation right sorted ) ”
  &&  “ (SegmentsBounded sorted ) ”
  &&  “ (SegmentsSortedByLeft sorted ) ”
  &&  “ (PrefixRightMaxima sorted prefix nb ) ”
  &&  “ (DirectedOverlapMaximumPrefix left right i best ) ”
  &&  (IntArray.full pref nb prefix )
  **  (SegArray.full a na left )
  **  (SegArray.full b nb sorted )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "ny" ) )) # Int  |->_)
  **  ((( &( "nx" ) )) # Int  |-> 0)
  **  (SegArray.undef_full retval_2 n )
  **  ((( &( "y" ) )) # Ptr  |-> retval_2)
  **  (SegArray.undef_full retval n )
  **  ((( &( "x" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "nx" ) )) # Int  |->_)
  **  (SegArray.undef_full retval_2 n )
  **  ((( &( "y" ) )) # Ptr  |-> retval_2)
  **  (SegArray.undef_full retval n )
  **  ((( &( "x" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "base" ) )) # Int64  |->_)
  **  ((( &( "ny" ) )) # Int  |-> 0)
  **  ((( &( "nx" ) )) # Int  |-> 0)
  **  (SegArray.undef_full retval_2 n )
  **  ((( &( "y" ) )) # Ptr  |-> retval_2)
  **  (SegArray.undef_full retval n )
  **  ((( &( "x" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int64  |-> 0)
  **  ((( &( "ny" ) )) # Int  |-> 0)
  **  ((( &( "nx" ) )) # Int  |-> 0)
  **  (SegArray.undef_full retval_2 n )
  **  ((( &( "y" ) )) # Ptr  |-> retval_2)
  **  (SegArray.undef_full retval n )
  **  ((( &( "x" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (((Znth i values 0) - (Znth i b_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i values 0) - (Znth i b_data 0) )) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "d" ) )) # Int  |-> ((Znth i values 0) - (Znth i b_data 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ ((base - d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (base - d )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> (base - d ))
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i b_data 0))
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ ((nx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nx + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> (base - d ))
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i b_data 0))
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= nx)) (PreH12 : (nx <= i)) (PreH13 : (0 <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH16 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH17 : (0 <= base)) (PreH18 : (base <= (999999999 * i ))) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "d" ) )) # Int  |-> ((Znth i values 0) - (Znth i b_data 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  “ ((base + d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (base + d )) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> (base + d ))
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i values 0))
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  “ ((ny + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ny + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> (base + d ))
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i values 0))
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> (nx + 1 ))
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> (base - d ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i b_data 0))
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> (nx + 1 ))
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> (base - d ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i b_data 0))
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> (ny + 1 ))
  **  ((( &( "base" ) )) # Int64  |-> (base + d ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i values 0))
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> (ny + 1 ))
  **  ((( &( "base" ) )) # Int64  |-> (base + d ))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i values 0))
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) <= 0)) (PreH2 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= nx)) (PreH13 : (nx <= i)) (PreH14 : (0 <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH17 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH18 : (0 <= base)) (PreH19 : (base <= (999999999 * i ))) (PreH20 : (SolverScanState values b_data i base increasing decreasing )) (PreH21 : (SegmentsBounded increasing )) (PreH22 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) <= 0)) (PreH2 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= nx)) (PreH13 : (nx <= i)) (PreH14 : (0 <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH17 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH18 : (0 <= base)) (PreH19 : (base <= (999999999 * i ))) (PreH20 : (SolverScanState values b_data i base increasing decreasing )) (PreH21 : (SegmentsBounded increasing )) (PreH22 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((base - (2 * best ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (base - (2 * best ) )) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((2 * best ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * best )) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (2 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 2) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (SegArray.undef_full retval_2 n )
  **  (SegArray.undef_full retval n )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  EX (increasing: (@list (Z * Z)))  (decreasing: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = 0) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (999999999 * 0 )) ”
  &&  “ (SolverScanState values b_data 0 0 increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full retval 0 increasing )
  **  (SegArray.undef_full (retval + (0 * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - 0 ) )
  **  (SegArray.full retval_2 0 decreasing )
  **  (SegArray.undef_full (retval_2 + (0 * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - 0 ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (SegArray.undef_full retval_2 n )
  **  (SegArray.undef_full retval n )
|--
  EX (increasing: (@list (Z * Z)))  (decreasing: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = 0) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (999999999 * 0 )) ”
  &&  “ (SolverScanState values b_data 0 0 increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (SegArray.full retval 0 increasing )
  **  (SegArray.undef_full (retval + (0 * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - 0 ) )
  **  (SegArray.full retval_2 0 decreasing )
  **  (SegArray.undef_full (retval_2 + (0 * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - 0 ) )
).

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) < 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= nx)) (PreH12 : (nx <= i)) (PreH13 : (0 <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH16 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH17 : (0 <= base)) (PreH18 : (base <= (999999999 * i ))) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (((Znth i values 0) - (Znth i b_data 0) ) = ((Znth i values 0) - (Znth i b_data 0) )) ”
  &&  “ (((Znth i values 0) - (Znth i b_data 0) ) < 0) ”
  &&  “ (SolverScanState values b_data i base increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_2 )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing_2 )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) < 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= nx)) (PreH12 : (nx <= i)) (PreH13 : (0 <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH16 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH17 : (0 <= base)) (PreH18 : (base <= (999999999 * i ))) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z)))  (x_2: Z)  (x_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (((Znth i values 0) - (Znth i b_data 0) ) < 0) ”
  &&  “ (SolverScanState values b_data i base increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> x_3)
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> x_2)
  **  (SegArray.full x nx increasing_2 )
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing_2 )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
).

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) > 0)) (PreH2 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= nx)) (PreH13 : (nx <= i)) (PreH14 : (0 <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH17 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH18 : (0 <= base)) (PreH19 : (base <= (999999999 * i ))) (PreH20 : (SolverScanState values b_data i base increasing decreasing )) (PreH21 : (SegmentsBounded increasing )) (PreH22 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (((Znth i values 0) - (Znth i b_data 0) ) = ((Znth i values 0) - (Znth i b_data 0) )) ”
  &&  “ (((Znth i values 0) - (Znth i b_data 0) ) > 0) ”
  &&  “ (SolverScanState values b_data i base increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_2 )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing_2 )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) > 0)) (PreH2 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= nx)) (PreH13 : (nx <= i)) (PreH14 : (0 <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH17 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH18 : (0 <= base)) (PreH19 : (base <= (999999999 * i ))) (PreH20 : (SolverScanState values b_data i base increasing decreasing )) (PreH21 : (SegmentsBounded increasing )) (PreH22 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z)))  (x_2: Z)  (x_3: Z) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (((Znth i values 0) - (Znth i b_data 0) ) > 0) ”
  &&  “ (SolverScanState values b_data i base increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> x_3)
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> x_2)
  **  (SegArray.full x nx increasing_2 )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing_2 )
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
).

Definition solver_entail_wit_4_1 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i b_data 0))
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (nx + 1 )) ”
  &&  “ ((nx + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = (nx + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = ny) ”
  &&  “ (0 <= (base - d )) ”
  &&  “ ((base - d ) <= (999999999 * (i + 1 ) )) ”
  &&  “ (SolverScanState values b_data (i + 1 ) (base - d ) increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x (nx + 1 ) increasing_2 )
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - (nx + 1 ) ) )
  **  (SegArray.full y ny decreasing_2 )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : ((Znth i b_data 0) <= INT_MAX)) (PreH2 : ((Znth i values 0) <= INT_MAX)) (PreH3 : ((Znth i b_data 0) >= INT_MIN)) (PreH4 : ((Znth i values 0) >= INT_MIN)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= nx)) (PreH14 : (nx <= i)) (PreH15 : (0 <= ny)) (PreH16 : (ny <= i)) (PreH17 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH18 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH19 : (0 <= base)) (PreH20 : (base <= (999999999 * i ))) (PreH21 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH22 : (d < 0)) (PreH23 : (SolverScanState values b_data i base increasing decreasing )) (PreH24 : (SegmentsBounded increasing )) (PreH25 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i b_data 0))
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (nx + 1 )) ”
  &&  “ ((nx + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = (nx + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = ny) ”
  &&  “ (0 <= (base - d )) ”
  &&  “ ((base - d ) <= (999999999 * (i + 1 ) )) ”
  &&  “ (SolverScanState values b_data (i + 1 ) (base - d ) increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  (SegArray.full x (nx + 1 ) increasing_2 )
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - (nx + 1 ) ) )
  **  (SegArray.full y ny decreasing_2 )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
).

Definition solver_entail_wit_4_2 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i values 0))
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= (i + 1 )) ”
  &&  “ (0 <= (ny + 1 )) ”
  &&  “ ((ny + 1 ) <= (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = (ny + 1 )) ”
  &&  “ (0 <= (base + d )) ”
  &&  “ ((base + d ) <= (999999999 * (i + 1 ) )) ”
  &&  “ (SolverScanState values b_data (i + 1 ) (base + d ) increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_2 )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y (ny + 1 ) decreasing_2 )
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - (ny + 1 ) ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : ((Znth i values 0) <= INT_MAX)) (PreH2 : ((Znth i b_data 0) <= INT_MAX)) (PreH3 : ((Znth i values 0) >= INT_MIN)) (PreH4 : ((Znth i b_data 0) >= INT_MIN)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= nx)) (PreH14 : (nx <= i)) (PreH15 : (0 <= ny)) (PreH16 : (ny <= i)) (PreH17 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH18 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH19 : (0 <= base)) (PreH20 : (base <= (999999999 * i ))) (PreH21 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH22 : (d > 0)) (PreH23 : (SolverScanState values b_data i base increasing decreasing )) (PreH24 : (SegmentsBounded increasing )) (PreH25 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |-> (Znth i values 0))
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= (i + 1 )) ”
  &&  “ (0 <= (ny + 1 )) ”
  &&  “ ((ny + 1 ) <= (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = (ny + 1 )) ”
  &&  “ (0 <= (base + d )) ”
  &&  “ ((base + d ) <= (999999999 * (i + 1 ) )) ”
  &&  “ (SolverScanState values b_data (i + 1 ) (base + d ) increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  (SegArray.full x nx increasing_2 )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y (ny + 1 ) decreasing_2 )
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - (ny + 1 ) ) )
).

Definition solver_entail_wit_4_3 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) <= 0)) (PreH2 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= nx)) (PreH13 : (nx <= i)) (PreH14 : (0 <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH17 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH18 : (0 <= base)) (PreH19 : (base <= (999999999 * i ))) (PreH20 : (SolverScanState values b_data i base increasing decreasing )) (PreH21 : (SegmentsBounded increasing )) (PreH22 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_2: (@list (Z * Z)))  (decreasing_2: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= (i + 1 )) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= (i + 1 )) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_2)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_2)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * (i + 1 ) )) ”
  &&  “ (SolverScanState values b_data (i + 1 ) base increasing_2 decreasing_2 ) ”
  &&  “ (SegmentsBounded increasing_2 ) ”
  &&  “ (SegmentsBounded decreasing_2 ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_2 )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing_2 )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) <= 0)) (PreH2 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= nx)) (PreH13 : (nx <= i)) (PreH14 : (0 <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH17 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH18 : (0 <= base)) (PreH19 : (base <= (999999999 * i ))) (PreH20 : (SolverScanState values b_data i base increasing decreasing )) (PreH21 : (SegmentsBounded increasing )) (PreH22 : (SegmentsBounded decreasing )),
  TT && emp 
|--
  “ (SolverScanState values b_data (i + 1 ) base increasing decreasing ) ”
  &&  emp
).

Definition solver_entail_wit_4_3_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z)  (PreH1 : (((Znth i values 0) - (Znth i b_data 0) ) <= 0)) (PreH2 : (((Znth i values 0) - (Znth i b_data 0) ) >= 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= nx)) (PreH13 : (nx <= i)) (PreH14 : (0 <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH17 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH18 : (0 <= base)) (PreH19 : (base <= (999999999 * i ))) (PreH20 : (SolverScanState values b_data i base increasing decreasing )) (PreH21 : (SegmentsBounded increasing )) (PreH22 : (SegmentsBounded decreasing )),
  (SolverScanState values b_data (i + 1 ) base increasing decreasing )
.

Definition solver_entail_wit_5 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= n) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= n) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * n )) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) ) ”
  &&  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) ) ”
  &&  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) ) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n))))) ”
  &&  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) ) ”
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) ) ”
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (base = (PairDistanceSum (values) (b_data))) ”
.

Definition solver_entail_wit_5_split_goal_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n))))) ”
.

Definition solver_entail_wit_5_split_goal_5 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n))))) ”
.

Definition solver_entail_wit_5_split_goal_spatial :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
.

Definition solver_entail_wit_6_1 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (SegArray.full y ny right_after )
  **  (SegArray.full x nx right_after_2 )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_after: (@list (Z * Z)))  (decreasing_after: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * n )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  “ (SwappingOverlapMaximum values b_data retval ) ”
  &&  “ (Spec values b_data (base - (2 * retval ) ) ) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_after)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_after)) = ny) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (nx: Z) (ny: Z) (base: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  TT && emp 
|--
  “ (Spec values b_data (base - (2 * retval ) ) ) ”
  &&  “ (SwappingOverlapMaximum values b_data retval ) ”
  &&  emp
).

Definition solver_entail_wit_6_1_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (nx: Z) (ny: Z) (base: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (Spec values b_data (base - (2 * retval ) ) )
.

Definition solver_entail_wit_6_1_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (nx: Z) (ny: Z) (base: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (SwappingOverlapMaximum values b_data retval )
.

Definition solver_entail_wit_6_2 :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (SegArray.full y ny right_after )
  **  (SegArray.full x nx right_after_2 )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  EX (increasing_after: (@list (Z * Z)))  (decreasing_after: (@list (Z * Z))) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * n )) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= 1000000000) ”
  &&  “ (SwappingOverlapMaximum values b_data retval_2 ) ”
  &&  “ (Spec values b_data (base - (2 * retval_2 ) ) ) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_after)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_after)) = ny) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (nx: Z) (ny: Z) (base: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  TT && emp 
|--
  “ (Spec values b_data (base - (2 * retval_2 ) ) ) ”
  &&  “ (SwappingOverlapMaximum values b_data retval_2 ) ”
  &&  emp
).

Definition solver_entail_wit_6_2_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (nx: Z) (ny: Z) (base: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (Spec values b_data (base - (2 * retval_2 ) ) )
.

Definition solver_entail_wit_6_2_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (nx: Z) (ny: Z) (base: Z) (retval: Z) (right_after: (@list (Z * Z))) (retval_2: Z) (right_after_2: (@list (Z * Z)))  (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Z * Z)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) right_after_2 )) (PreH4 : (SegmentsBounded right_after_2 )) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) retval_2 )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH10 : (SegmentsBounded right_after )) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH12 : (0 <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : (0 <= nx)) (PreH23 : (nx <= n)) (PreH24 : (0 <= ny)) (PreH25 : (ny <= n)) (PreH26 : (0 <= base)) (PreH27 : (base <= (999999999 * n ))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (SwappingOverlapMaximum values b_data retval_2 )
.

Definition solver_return_wit_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (Spec values b_data (base - (2 * best ) ) ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
.

Definition solver_partial_solve_wit_1_pure :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 200000)) (PreH4 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  ((( &( "y" ) )) # Ptr  |->_)
  **  (SegArray.undef_full retval n )
  **  ((( &( "x" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  ((( &( "y" ) )) # Ptr  |->_)
  **  (SegArray.undef_full retval n )
  **  ((( &( "x" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
).

Definition solver_partial_solve_wit_1_pure_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (1 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  ((( &( "y" ) )) # Ptr  |->_)
  **  (SegArray.undef_full retval n )
  **  ((( &( "x" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
.

Definition solver_partial_solve_wit_1_aux :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 200000)) (PreH4 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (SegArray.undef_full retval n )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (0 <= n) ”
  &&  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
  &&  “ (retval <> 0) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (SegArray.undef_full retval n )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
.

Definition solver_partial_solve_wit_1 := solver_partial_solve_wit_1_pure -> solver_partial_solve_wit_1_aux.

Definition solver_partial_solve_wit_2_pure :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z)  (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 200000)) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  ((( &( "x" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "x" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
).

Definition solver_partial_solve_wit_2_pure_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "x" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
.

Definition solver_partial_solve_wit_2_aux :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z)  (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 200000)) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
|--
  “ (0 <= n) ”
  &&  “ (SegmentAllocationSize (n * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ) ) n ) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
.

Definition solver_partial_solve_wit_2 := solver_partial_solve_wit_2_pure -> solver_partial_solve_wit_2_aux.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (SolverScanState values b_data i base increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= nx)) (PreH11 : (nx <= i)) (PreH12 : (0 <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH15 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH16 : (0 <= base)) (PreH17 : (base <= (999999999 * i ))) (PreH18 : (SolverScanState values b_data i base increasing decreasing )) (PreH19 : (SegmentsBounded increasing )) (PreH20 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (SolverScanState values b_data i base increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i b_data 0))
  **  (IntArray.missing_i b i 0 n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (d = ((Znth i values 0) - (Znth i b_data 0) )) ”
  &&  “ (d < 0) ”
  &&  “ (SolverScanState values b_data i base increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d < 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (d = ((Znth i values 0) - (Znth i b_data 0) )) ”
  &&  “ (d < 0) ”
  &&  “ (SolverScanState values b_data i base increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i b_data 0))
  **  (IntArray.missing_i b i 0 n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i values 0))
  **  ((&(((RE_const ((x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (x + ((nx + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - nx ) - 1 ) )
  **  (SegArray.full y ny decreasing )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (d = ((Znth i values 0) - (Znth i b_data 0) )) ”
  &&  “ (d > 0) ”
  &&  “ (SolverScanState values b_data i base increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (((b + (i * sizeof(INT)))) # Int  |-> (Znth i b_data 0))
  **  (IntArray.missing_i b i 0 n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |->_)
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing: (@list (Z * Z))) (decreasing: (@list (Z * Z))) (i: Z) (nx: Z) (ny: Z) (base: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= nx)) (PreH10 : (nx <= i)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Z * Z)) (increasing)) = nx)) (PreH14 : (((@Zlength (Z * Z)) (decreasing)) = ny)) (PreH15 : (0 <= base)) (PreH16 : (base <= (999999999 * i ))) (PreH17 : (d = ((Znth i values 0) - (Znth i b_data 0) ))) (PreH18 : (d > 0)) (PreH19 : (SolverScanState values b_data i base increasing decreasing )) (PreH20 : (SegmentsBounded increasing )) (PreH21 : (SegmentsBounded decreasing )),
  (IntArray.full b n b_data )
  **  (IntArray.full a n values )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= i) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= i) ”
  &&  “ (((@Zlength (Z * Z)) (increasing)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing)) = ny) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * i )) ”
  &&  “ (d = ((Znth i values 0) - (Znth i b_data 0) )) ”
  &&  “ (d > 0) ”
  &&  “ (SolverScanState values b_data i base increasing decreasing ) ”
  &&  “ (SegmentsBounded increasing ) ”
  &&  “ (SegmentsBounded decreasing ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing )
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "l")) # Int  |-> (Znth i b_data 0))
  **  ((&(((RE_const ((y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" )))) (FET_struct "anonymous P087_1513F_swapping_problem struct 1"))) ->ₛ "r")) # Int  |->_)
  **  (SegArray.undef_full (y + ((ny + 1 ) * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) ((n - ny ) - 1 ) )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z) (retval: Z) (right_after: (@list (Z * Z)))  (PreH1 : (((@Zlength (Z * Z)) (right_after)) = ny)) (PreH2 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after )) (PreH3 : (SegmentsBounded right_after )) (PreH4 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1000000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH13 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH14 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH15 : (0 <= nx)) (PreH16 : (nx <= n)) (PreH17 : (0 <= ny)) (PreH18 : (ny <= n)) (PreH19 : (0 <= base)) (PreH20 : (base <= (999999999 * n ))) (PreH21 : (base = (PairDistanceSum (values) (b_data)))) (PreH22 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH23 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.full y ny right_after )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (ny = ((@Zlength (Z * Z)) (right_after))) ”
  &&  “ (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (((@Zlength Z) (values))))))) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= 200000) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= 200000) ”
  &&  “ (SegmentsBounded right_after ) ”
  &&  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) ) ”
  &&  “ (((@Zlength (Z * Z)) (right_after)) = ny) ”
  &&  “ (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after ) ”
  &&  “ (SegmentsBounded right_after ) ”
  &&  “ (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= n) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= n) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * n )) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) ) ”
  &&  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) ) ”
  &&  (SegArray.full y ny right_after )
  **  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (((@Zlength Z) (values)))) )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (nx: Z) (ny: Z) (base: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000)))) (PreH7 : (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH8 : (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH9 : (0 <= nx)) (PreH10 : (nx <= n)) (PreH11 : (0 <= ny)) (PreH12 : (ny <= n)) (PreH13 : (0 <= base)) (PreH14 : (base <= (999999999 * n ))) (PreH15 : (base = (PairDistanceSum (values) (b_data)))) (PreH16 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) )) (PreH17 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) )),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= 200000) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= 200000) ”
  &&  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) ) ”
  &&  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) ) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k b_data 0)) /\ ((Znth k b_data 0) <= 1000000000))) ”
  &&  “ (nx = ((@Zlength (Z * Z)) ((IncreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (ny = ((@Zlength (Z * Z)) ((DecreasingIntervals (values) (b_data) (n))))) ”
  &&  “ (0 <= nx) ”
  &&  “ (nx <= n) ”
  &&  “ (0 <= ny) ”
  &&  “ (ny <= n) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * n )) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)) ) ”
  &&  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)) ) ”
  &&  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)) )
  **  (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)) )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
.

Definition solver_partial_solve_wit_11_pure :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (ny <= n) ”
  &&  “ (0 <= ny) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (base <= INT64_MAX)) (PreH2 : (base >= INT64_MIN)) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : (0 <= base)) (PreH21 : (base <= (999999999 * n ))) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best )) (PreH25 : (Spec values b_data (base - (2 * best ) ) )) (PreH26 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (0 <= ny) ”
  &&  “ (ny <= n) ”
).

Definition solver_partial_solve_wit_11_pure_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (base <= INT64_MAX)) (PreH2 : (base >= INT64_MIN)) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : (0 <= base)) (PreH21 : (base <= (999999999 * n ))) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best )) (PreH25 : (Spec values b_data (base - (2 * best ) ) )) (PreH26 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (0 <= ny) ”
.

Definition solver_partial_solve_wit_11_pure_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (base <= INT64_MAX)) (PreH2 : (base >= INT64_MIN)) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : (0 <= base)) (PreH21 : (base <= (999999999 * n ))) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best )) (PreH25 : (Spec values b_data (base - (2 * best ) ) )) (PreH26 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (ny <= n) ”
.

Definition solver_partial_solve_wit_11_aux :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
|--
  “ (0 <= ny) ”
  &&  “ (ny <= n) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_after)) = ny) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * n )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (SwappingOverlapMaximum values b_data best ) ”
  &&  “ (Spec values b_data (base - (2 * best ) ) ) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_after)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_after)) = ny) ”
  &&  (SegArray.full y ny decreasing_after )
  **  (SegArray.undef_full (y + (ny * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - ny ) )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
.

Definition solver_partial_solve_wit_11 := solver_partial_solve_wit_11_pure -> solver_partial_solve_wit_11_aux.

Definition solver_partial_solve_wit_12_pure :=
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (nx <= n) ”
  &&  “ (0 <= nx) ”
) \/
(
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (base <= INT64_MAX)) (PreH2 : (base >= INT64_MIN)) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : (0 <= base)) (PreH21 : (base <= (999999999 * n ))) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best )) (PreH25 : (Spec values b_data (base - (2 * best ) ) )) (PreH26 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (0 <= nx) ”
  &&  “ (nx <= n) ”
).

Definition solver_partial_solve_wit_12_pure_split_goal_1 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (base <= INT64_MAX)) (PreH2 : (base >= INT64_MIN)) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : (0 <= base)) (PreH21 : (base <= (999999999 * n ))) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best )) (PreH25 : (Spec values b_data (base - (2 * best ) ) )) (PreH26 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (0 <= nx) ”
.

Definition solver_partial_solve_wit_12_pure_split_goal_2 :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (p_p_v: Z) (q_p_v: Z) (x: Z) (y: Z)  (PreH1 : (base <= INT64_MAX)) (PreH2 : (base >= INT64_MIN)) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : (0 <= base)) (PreH21 : (base <= (999999999 * n ))) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best )) (PreH25 : (Spec values b_data (base - (2 * best ) ) )) (PreH26 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "nx" ) )) # Int  |-> nx)
  **  ((( &( "ny" ) )) # Int  |-> ny)
  **  ((( &( "p" ) )) # Int  |-> p_p_v)
  **  ((( &( "q" ) )) # Int  |-> q_p_v)
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (nx <= n) ”
.

Definition solver_partial_solve_wit_12_aux :=
forall (values: (@list Z)) (b_data: (@list Z)) (n: Z) (a: Z) (b: Z) (increasing_after: (@list (Z * Z))) (decreasing_after: (@list (Z * Z))) (base: Z) (best: Z) (nx: Z) (ny: Z) (x: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (b_data)) = ((@Zlength Z) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : (0 <= base)) (PreH7 : (base <= (999999999 * n ))) (PreH8 : (0 <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best )) (PreH11 : (Spec values b_data (base - (2 * best ) ) )) (PreH12 : (((@Zlength (Z * Z)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Z * Z)) (decreasing_after)) = ny)),
  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
  **  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
|--
  “ (0 <= nx) ”
  &&  “ (nx <= n) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_after)) = nx) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (b_data)) = ((@Zlength Z) (values))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (base = (PairDistanceSum (values) (b_data))) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= (999999999 * n )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000000) ”
  &&  “ (SwappingOverlapMaximum values b_data best ) ”
  &&  “ (Spec values b_data (base - (2 * best ) ) ) ”
  &&  “ (((@Zlength (Z * Z)) (increasing_after)) = nx) ”
  &&  “ (((@Zlength (Z * Z)) (decreasing_after)) = ny) ”
  &&  (SegArray.full x nx increasing_after )
  **  (SegArray.undef_full (x + (nx * sizeof( struct "anonymous P087_1513F_swapping_problem struct 1" ))) (n - nx ) )
  **  (IntArray.full a n values )
  **  (IntArray.full b n b_data )
.

Definition solver_partial_solve_wit_12 := solver_partial_solve_wit_12_pure -> solver_partial_solve_wit_12_aux.

Module Type VC_Correct.


Axiom proof_of_overlap_safety_wit_1 : overlap_safety_wit_1.
Axiom proof_of_overlap_safety_wit_2 : overlap_safety_wit_2.
Axiom proof_of_overlap_safety_wit_3 : overlap_safety_wit_3.
Axiom proof_of_overlap_safety_wit_4 : overlap_safety_wit_4.
Axiom proof_of_overlap_safety_wit_5 : overlap_safety_wit_5.
Axiom proof_of_overlap_safety_wit_6 : overlap_safety_wit_6.
Axiom proof_of_overlap_safety_wit_7 : overlap_safety_wit_7.
Axiom proof_of_overlap_safety_wit_8 : overlap_safety_wit_8.
Axiom proof_of_overlap_safety_wit_9 : overlap_safety_wit_9.
Axiom proof_of_overlap_safety_wit_10 : overlap_safety_wit_10.
Axiom proof_of_overlap_safety_wit_11 : overlap_safety_wit_11.
Axiom proof_of_overlap_safety_wit_12 : overlap_safety_wit_12.
Axiom proof_of_overlap_safety_wit_13 : overlap_safety_wit_13.
Axiom proof_of_overlap_safety_wit_14 : overlap_safety_wit_14.
Axiom proof_of_overlap_safety_wit_15 : overlap_safety_wit_15.
Axiom proof_of_overlap_safety_wit_16 : overlap_safety_wit_16.
Axiom proof_of_overlap_safety_wit_17 : overlap_safety_wit_17.
Axiom proof_of_overlap_safety_wit_18 : overlap_safety_wit_18.
Axiom proof_of_overlap_safety_wit_19 : overlap_safety_wit_19.
Axiom proof_of_overlap_safety_wit_20 : overlap_safety_wit_20.
Axiom proof_of_overlap_safety_wit_21 : overlap_safety_wit_21.
Axiom proof_of_overlap_safety_wit_22 : overlap_safety_wit_22.
Axiom proof_of_overlap_safety_wit_23 : overlap_safety_wit_23.
Axiom proof_of_overlap_safety_wit_24 : overlap_safety_wit_24.
Axiom proof_of_overlap_safety_wit_25 : overlap_safety_wit_25.
Axiom proof_of_overlap_safety_wit_26 : overlap_safety_wit_26.
Axiom proof_of_overlap_safety_wit_27 : overlap_safety_wit_27.
Axiom proof_of_overlap_safety_wit_28 : overlap_safety_wit_28.
Axiom proof_of_overlap_safety_wit_29 : overlap_safety_wit_29.
Axiom proof_of_overlap_safety_wit_30 : overlap_safety_wit_30.
Axiom proof_of_overlap_safety_wit_31 : overlap_safety_wit_31.
Axiom proof_of_overlap_safety_wit_32 : overlap_safety_wit_32.
Axiom proof_of_overlap_safety_wit_33 : overlap_safety_wit_33.
Axiom proof_of_overlap_safety_wit_34 : overlap_safety_wit_34.
Axiom proof_of_overlap_safety_wit_35 : overlap_safety_wit_35.
Axiom proof_of_overlap_safety_wit_36 : overlap_safety_wit_36.
Axiom proof_of_overlap_safety_wit_37 : overlap_safety_wit_37.
Axiom proof_of_overlap_entail_wit_1 : overlap_entail_wit_1.
Axiom proof_of_overlap_entail_wit_2 : overlap_entail_wit_2.
Axiom proof_of_overlap_entail_wit_3_1 : overlap_entail_wit_3_1.
Axiom proof_of_overlap_entail_wit_3_2 : overlap_entail_wit_3_2.
Axiom proof_of_overlap_entail_wit_3_3 : overlap_entail_wit_3_3.
Axiom proof_of_overlap_entail_wit_4 : overlap_entail_wit_4.
Axiom proof_of_overlap_entail_wit_5 : overlap_entail_wit_5.
Axiom proof_of_overlap_entail_wit_6 : overlap_entail_wit_6.
Axiom proof_of_overlap_entail_wit_7_1 : overlap_entail_wit_7_1.
Axiom proof_of_overlap_entail_wit_7_2 : overlap_entail_wit_7_2.
Axiom proof_of_overlap_entail_wit_8 : overlap_entail_wit_8.
Axiom proof_of_overlap_entail_wit_9_1 : overlap_entail_wit_9_1.
Axiom proof_of_overlap_entail_wit_9_2 : overlap_entail_wit_9_2.
Axiom proof_of_overlap_entail_wit_9_3 : overlap_entail_wit_9_3.
Axiom proof_of_overlap_entail_wit_9_4 : overlap_entail_wit_9_4.
Axiom proof_of_overlap_entail_wit_9_5 : overlap_entail_wit_9_5.
Axiom proof_of_overlap_return_wit_1 : overlap_return_wit_1.
Axiom proof_of_overlap_return_wit_2 : overlap_return_wit_2.
Axiom proof_of_overlap_return_wit_3 : overlap_return_wit_3.
Axiom proof_of_overlap_partial_solve_wit_1_pure : overlap_partial_solve_wit_1_pure.
Axiom proof_of_overlap_partial_solve_wit_1 : overlap_partial_solve_wit_1.
Axiom proof_of_overlap_partial_solve_wit_2 : overlap_partial_solve_wit_2.
Axiom proof_of_overlap_partial_solve_wit_3 : overlap_partial_solve_wit_3.
Axiom proof_of_overlap_partial_solve_wit_4 : overlap_partial_solve_wit_4.
Axiom proof_of_overlap_partial_solve_wit_5 : overlap_partial_solve_wit_5.
Axiom proof_of_overlap_partial_solve_wit_6 : overlap_partial_solve_wit_6.
Axiom proof_of_overlap_partial_solve_wit_7 : overlap_partial_solve_wit_7.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.

End VC_Correct.
