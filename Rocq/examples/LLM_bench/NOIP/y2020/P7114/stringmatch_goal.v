From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7114 Require Import stringmatch_c_program.
From SimpleC.Verification.BuiltIn Require Import common_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import common_strategy_proof.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_proof.
From SimpleC.Verification.BuiltIn Require Import char_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import char_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7114 Require Import stringmatch_c_program_spec.
Import stringmatch_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7114.stringmatch_lib.
Local Open Scope sac_scope.

(*----- Function build_z -----*)

Definition build_z_safety_wit_1 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_z_safety_wit_2 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_z_safety_wit_3 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_z_safety_wit_4 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (((z + (0 * sizeof(INT)))) # Int  |-> n)
  **  (IntArray.undef_seg z 1 n )
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (CharArray.full s n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_z_safety_wit_5 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = i)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH15 : (ZPrefixTable l zz i )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
  **  (IntArray.full z i zz )
  **  (IntArray.undef_seg z i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_z_safety_wit_6 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i < right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
|--
  “ ((i - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - left )) ”
.

Definition build_z_safety_wit_7 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i < right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
|--
  “ ((right - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - i )) ”
.

Definition build_z_safety_wit_8 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
|--
  “ ((right - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - i )) ”
.

Definition build_z_safety_wit_9 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= left)) (PreH8 : (left < i)) (PreH9 : (0 <= right)) (PreH10 : (right <= n)) (PreH11 : ((left = 0) -> (right = 0))) (PreH12 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH13 : (0 <= (Znth i zz 0))) (PreH14 : ((Znth i zz 0) <= (n - i ))) (PreH15 : (PrefixMatch l i (Znth i zz 0) )) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth i zz 0) )) ”
.

Definition build_z_safety_wit_10 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : (0 <= (Znth i zz 0))) (PreH15 : ((Znth i zz 0) <= (n - i ))) (PreH16 : (PrefixMatch l i (Znth i zz 0) )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth i zz 0) )) ”
.

Definition build_z_safety_wit_11 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ (((Znth i zz 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i zz 0) + 1 )) ”
.

Definition build_z_safety_wit_12 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_z_safety_wit_13 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth i zz 0) )) ”
.

Definition build_z_safety_wit_14 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : (0 <= (Znth i zz 0))) (PreH15 : ((Znth i zz 0) <= (n - i ))) (PreH16 : (PrefixMatch l i (Znth i zz 0) )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth i zz 0) )) ”
.

Definition build_z_safety_wit_15 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> i)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth i zz 0) )) ”
.

Definition build_z_safety_wit_16 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> i)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth i zz 0) )) ”
.

Definition build_z_safety_wit_17 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> i)
  **  ((( &( "right" ) )) # Int  |-> (i + (Znth i zz 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_z_safety_wit_18 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> i)
  **  ((( &( "right" ) )) # Int  |-> (i + (Znth i zz 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_z_safety_wit_19 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> i)
  **  ((( &( "right" ) )) # Int  |-> (i + (Znth i zz 0) ))
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_z_safety_wit_20 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> i)
  **  ((( &( "right" ) )) # Int  |-> (i + (Znth i zz 0) ))
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_z_safety_wit_21 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_z_safety_wit_22 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_z_safety_wit_23 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_z_safety_wit_24 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_z_entail_wit_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (((z + (0 * sizeof(INT)))) # Int  |-> n)
  **  (IntArray.undef_seg z 1 n )
  **  (CharArray.full s n l )
|--
  EX (zz: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((0 = 0) -> (0 = 0)) ”
  &&  “ ((0 < 0) -> (0 = (0 + (Znth 0 zz 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz 1 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z 1 zz )
  **  (IntArray.undef_seg z 1 n )
) \/
(
forall (l: (@list Z)) (n: Z) (z: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (((z + (0 * sizeof(INT)))) # Int  |-> n)
|--
  EX (zz: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((0 = 0) -> (0 = 0)) ”
  &&  “ ((0 < 0) -> (0 = (0 + (Znth 0 zz 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz 1 ) ”
  &&  (IntArray.full z 1 zz )
).

Definition build_z_entail_wit_2_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz_2 0) ))) ”
  &&  “ (0 <= (Znth i zz_2 0)) ”
  &&  “ ((Znth i zz_2 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz_2 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 i ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) i ) ”
  &&  “ (PrefixMatch l i (Znth i ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0) ) ”
  &&  “ ((Znth i ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0) <= (n - i )) ”
  &&  “ (0 <= (Znth i ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0) ))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))))) = (i + 1 )) ”
  &&  emp
).

Definition build_z_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (ZPrefixTable l ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) i )
.

Definition build_z_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (PrefixMatch l i (Znth i ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0) )
.

Definition build_z_entail_wit_2_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  ((Znth i ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0) <= (n - i ))
.

Definition build_z_entail_wit_2_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (0 <= (Znth i ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0))
.

Definition build_z_entail_wit_2_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  ((0 < left) -> (right = (left + (Znth left ((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) 0) )))
.

Definition build_z_entail_wit_2_1_split_goal_6 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (((@Zlength Z) (((@replace_Znth Z) (i) ((right - i )) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))))) = (i + 1 ))
.

Definition build_z_entail_wit_2_2 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) <= (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz_2 0) ))) ”
  &&  “ (0 <= (Znth i zz_2 0)) ”
  &&  “ ((Znth i zz_2 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz_2 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 i ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) <= (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) i ) ”
  &&  “ (PrefixMatch l i (Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) ) ”
  &&  “ (0 <= (Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) ))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) = (i + 1 )) ”
  &&  emp
).

Definition build_z_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) <= (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (ZPrefixTable l ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) i )
.

Definition build_z_entail_wit_2_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) <= (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (PrefixMatch l i (Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) )
.

Definition build_z_entail_wit_2_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) <= (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (0 <= (Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0))
.

Definition build_z_entail_wit_2_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) <= (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  ((0 < left) -> (right = (left + (Znth left ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) )))
.

Definition build_z_entail_wit_2_2_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) <= (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))))) = (i + 1 ))
.

Definition build_z_entail_wit_2_3 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz_2 0) ))) ”
  &&  “ (0 <= (Znth i zz_2 0)) ”
  &&  “ ((Znth i zz_2 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz_2 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 i ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) i ) ”
  &&  “ (PrefixMatch l i (Znth i ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0) ) ”
  &&  “ ((Znth i ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0) <= (n - i )) ”
  &&  “ (0 <= (Znth i ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0) ))) ”
  &&  “ (((@Zlength Z) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition build_z_entail_wit_2_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (ZPrefixTable l ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) i )
.

Definition build_z_entail_wit_2_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (PrefixMatch l i (Znth i ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0) )
.

Definition build_z_entail_wit_2_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  ((Znth i ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0) <= (n - i ))
.

Definition build_z_entail_wit_2_3_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (0 <= (Znth i ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0))
.

Definition build_z_entail_wit_2_3_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  ((0 < left) -> (right = (left + (Znth left ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0) )))
.

Definition build_z_entail_wit_2_3_split_goal_6 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (((@Zlength Z) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition build_z_entail_wit_3 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz_2 0) ))) ”
  &&  “ (0 <= (Znth i zz_2 0)) ”
  &&  “ ((Znth i zz_2 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz_2 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 i ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) i ) ”
  &&  “ (PrefixMatch l i (Znth i ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0) ) ”
  &&  “ ((Znth i ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0) <= (n - i )) ”
  &&  “ (0 <= (Znth i ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0) ))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)))) = (i + 1 )) ”
  &&  emp
).

Definition build_z_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (ZPrefixTable l ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) i )
.

Definition build_z_entail_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (PrefixMatch l i (Znth i ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0) )
.

Definition build_z_entail_wit_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  ((Znth i ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0) <= (n - i ))
.

Definition build_z_entail_wit_3_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (0 <= (Znth i ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0))
.

Definition build_z_entail_wit_3_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  ((0 < left) -> (right = (left + (Znth left ((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)) 0) )))
.

Definition build_z_entail_wit_3_split_goal_6 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (((@Zlength Z) (((@replace_Znth Z) (i) (((Znth i zz 0) + 1 )) (zz)))) = (i + 1 ))
.

Definition build_z_entail_wit_4_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (0 <= (i + (Znth i zz 0) )) ”
  &&  “ ((i + (Znth i zz 0) ) <= n) ”
  &&  “ ((i = 0) -> ((i + (Znth i zz 0) ) = 0)) ”
  &&  “ ((0 < i) -> ((i + (Znth i zz 0) ) = (i + (Znth i zz_2 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 (i + 1 ) ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l zz (i + 1 ) ) ”
  &&  emp
).

Definition build_z_entail_wit_4_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (ZPrefixTable l zz (i + 1 ) )
.

Definition build_z_entail_wit_4_2 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (0 <= (i + (Znth i zz 0) )) ”
  &&  “ ((i + (Znth i zz 0) ) <= n) ”
  &&  “ ((i = 0) -> ((i + (Znth i zz 0) ) = 0)) ”
  &&  “ ((0 < i) -> ((i + (Znth i zz 0) ) = (i + (Znth i zz_2 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 (i + 1 ) ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l zz (i + 1 ) ) ”
  &&  emp
).

Definition build_z_entail_wit_4_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (ZPrefixTable l zz (i + 1 ) )
.

Definition build_z_entail_wit_4_3 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (i + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz_2 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 (i + 1 ) ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l zz (i + 1 ) ) ”
  &&  emp
).

Definition build_z_entail_wit_4_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (ZPrefixTable l zz (i + 1 ) )
.

Definition build_z_entail_wit_4_4 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  EX (zz_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = (i + 1 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (i + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz_2 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 (i + 1 ) ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz_2 )
  **  (IntArray.undef_seg z (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  TT && emp 
|--
  “ (ZPrefixTable l zz (i + 1 ) ) ”
  &&  emp
).

Definition build_z_entail_wit_4_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) <= right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (ZPrefixTable l zz (i + 1 ) )
.

Definition build_z_return_wit_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = i)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH15 : (ZPrefixTable l zz i )),
  (CharArray.full s n l )
  **  (IntArray.full z i zz )
  **  (IntArray.undef_seg z i n )
|--
  EX (zz_2: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = i)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH15 : (ZPrefixTable l zz i )),
  (IntArray.full z i zz )
|--
  EX (zz_2: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  (IntArray.full z n zz_2 )
).

Definition build_z_partial_solve_wit_1 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (((z + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg z 1 n )
  **  (CharArray.full s n l )
.

Definition build_z_partial_solve_wit_2 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = i)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH15 : (ZPrefixTable l zz i )),
  (CharArray.full s n l )
  **  (IntArray.full z i zz )
  **  (IntArray.undef_seg z i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = i) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
  **  (IntArray.full z i zz )
.

Definition build_z_partial_solve_wit_3 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i < right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
|--
  “ (i < right) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = i) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + ((i - left ) * sizeof(INT)))) # Int  |-> (Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (IntArray.missing_i z (i - left ) 0 (i + 1 ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
.

Definition build_z_partial_solve_wit_4 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i < right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
|--
  “ (i < right) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = i) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i z i 0 (i + 1 ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
.

Definition build_z_partial_solve_wit_5 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (i < right)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = i)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
|--
  “ (i < right) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = i) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
.

Definition build_z_partial_solve_wit_6 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i ))) (PreH2 : (i < right)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = i)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
|--
  “ ((Znth i ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) 0) > (right - i )) ”
  &&  “ (i < right) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = i) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i z i 0 (i + 1 ) ((@replace_Znth Z) (i) ((Znth (i - left ) ((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (zz) (((@cons Z) (0) ((@nil Z))))))) )
  **  (IntArray.undef_seg z (i + 1 ) n )
  **  (CharArray.full s n l )
.

Definition build_z_partial_solve_wit_7 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= left)) (PreH8 : (left < i)) (PreH9 : (0 <= right)) (PreH10 : (right <= n)) (PreH11 : ((left = 0) -> (right = 0))) (PreH12 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH13 : (0 <= (Znth i zz 0))) (PreH14 : ((Znth i zz 0) <= (n - i ))) (PreH15 : (PrefixMatch l i (Znth i zz 0) )) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH17 : (ZPrefixTable l zz i )),
  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_8 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : (0 <= (Znth i zz 0))) (PreH15 : ((Znth i zz 0) <= (n - i ))) (PreH16 : (PrefixMatch l i (Znth i zz 0) )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_9 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : (0 <= (Znth i zz 0))) (PreH15 : ((Znth i zz 0) <= (n - i ))) (PreH16 : (PrefixMatch l i (Znth i zz 0) )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((s + ((Znth i zz 0) * sizeof(CHAR)))) # Char  |-> (Znth (Znth i zz 0) l 0))
  **  (CharArray.missing_i s (Znth i zz 0) 0 n l )
  **  (IntArray.full z (i + 1 ) zz )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_10 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : (0 <= (Znth i zz 0))) (PreH15 : ((Znth i zz 0) <= (n - i ))) (PreH16 : (PrefixMatch l i (Znth i zz 0) )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz i )),
  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_11 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : (0 <= (Znth i zz 0))) (PreH15 : ((Znth i zz 0) <= (n - i ))) (PreH16 : (PrefixMatch l i (Znth i zz 0) )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((s + ((i + (Znth i zz 0) ) * sizeof(CHAR)))) # Char  |-> (Znth (i + (Znth i zz 0) ) l 0))
  **  (CharArray.missing_i s (i + (Znth i zz 0) ) 0 n l )
  **  (IntArray.full z (i + 1 ) zz )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_12 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0)) ”
  &&  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_13 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((Znth (Znth i zz 0) l 0) = (Znth (i + (Znth i zz 0) ) l 0)) ”
  &&  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_14 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= left)) (PreH9 : (left < i)) (PreH10 : (0 <= right)) (PreH11 : (right <= n)) (PreH12 : ((left = 0) -> (right = 0))) (PreH13 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH14 : (0 <= (Znth i zz 0))) (PreH15 : ((Znth i zz 0) <= (n - i ))) (PreH16 : (PrefixMatch l i (Znth i zz 0) )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_15 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH2 : ((i + (Znth i zz 0) ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (CharArray.full s n l )
  **  (IntArray.full z (i + 1 ) zz )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0)) ”
  &&  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_16 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((i + (Znth i zz 0) ) >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= left)) (PreH10 : (left < i)) (PreH11 : (0 <= right)) (PreH12 : (right <= n)) (PreH13 : ((left = 0) -> (right = 0))) (PreH14 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH15 : (0 <= (Znth i zz 0))) (PreH16 : ((Znth i zz 0) <= (n - i ))) (PreH17 : (PrefixMatch l i (Znth i zz 0) )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH19 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) > right) ”
  &&  “ ((i + (Znth i zz 0) ) >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

Definition build_z_partial_solve_wit_17 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (zz: (@list Z)) (i: Z) (left: Z) (right: Z)  (PreH1 : ((i + (Znth i zz 0) ) > right)) (PreH2 : ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0))) (PreH3 : ((i + (Znth i zz 0) ) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = (i + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= left)) (PreH11 : (left < i)) (PreH12 : (0 <= right)) (PreH13 : (right <= n)) (PreH14 : ((left = 0) -> (right = 0))) (PreH15 : ((0 < left) -> (right = (left + (Znth left zz 0) )))) (PreH16 : (0 <= (Znth i zz 0))) (PreH17 : ((Znth i zz 0) <= (n - i ))) (PreH18 : (PrefixMatch l i (Znth i zz 0) )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH20 : (ZPrefixTable l zz i )),
  (IntArray.full z (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
|--
  “ ((i + (Znth i zz 0) ) > right) ”
  &&  “ ((Znth (Znth i zz 0) l 0) <> (Znth (i + (Znth i zz 0) ) l 0)) ”
  &&  “ ((i + (Znth i zz 0) ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = (i + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= left) ”
  &&  “ (left < i) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= n) ”
  &&  “ ((left = 0) -> (right = 0)) ”
  &&  “ ((0 < left) -> (right = (left + (Znth left zz 0) ))) ”
  &&  “ (0 <= (Znth i zz 0)) ”
  &&  “ ((Znth i zz 0) <= (n - i )) ”
  &&  “ (PrefixMatch l i (Znth i zz 0) ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz i ) ”
  &&  (((z + (i * sizeof(INT)))) # Int  |-> (Znth i zz 0))
  **  (IntArray.missing_i z i 0 (i + 1 ) zz )
  **  (CharArray.full s n l )
  **  (IntArray.undef_seg z (i + 1 ) n )
.

(*----- Function count_decompositions -----*)

Definition count_decompositions_safety_wit_1 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "odd" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "parity" ) ) 26 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_2 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "odd" ) )) # Int  |-> 0)
  **  (IntArray.undef_full ( &( "parity" ) ) 26 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_3 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (odd = 0)) (PreH4 : (0 <= j)) (PreH5 : (j <= 26)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "parity" ) ) j 26 )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition count_decompositions_safety_wit_4 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "parity" ) ) j 26 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_5 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (IntArray.seg ( &( "parity" ) ) 0 (j + 1 ) ((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "parity" ) ) (j + 1 ) 26 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_decompositions_safety_wit_6 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (IntArray.seg ( &( "parity" ) ) 0 (j + 1 ) ((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "parity" ) ) (j + 1 ) 26 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_7 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z) (zz: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (zz)) = n)) (PreH3 : (ZPrefixTable l zz n )) (PreH4 : (j >= 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1048576)) (PreH7 : (odd = 0)) (PreH8 : (0 <= j)) (PreH9 : (j <= 26)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_8 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z) (zz: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (zz)) = n)) (PreH3 : (ZPrefixTable l zz n )) (PreH4 : (j >= 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1048576)) (PreH7 : (odd = 0)) (PreH8 : (0 <= j)) (PreH9 : (j <= 26)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_seg suffix_odd 0 n )
  **  (((suffix_odd + (n * sizeof(INT)))) # Int  |-> 0)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition count_decompositions_safety_wit_9 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z) (zz: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (zz)) = n)) (PreH3 : (ZPrefixTable l zz n )) (PreH4 : (j >= 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1048576)) (PreH7 : (odd = 0)) (PreH8 : (0 <= j)) (PreH9 : (j <= 26)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_seg suffix_odd 0 n )
  **  (((suffix_odd + (n * sizeof(INT)))) # Int  |-> 0)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_10 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : ((-1) <= i)) (PreH4 : (i < n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = n)) (PreH7 : (((@Zlength Z) (ss)) = (n - i ))) (PreH8 : (((@Zlength Z) (p)) = 26)) (PreH9 : (0 <= odd)) (PreH10 : (odd <= 26)) (PreH11 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss (i + 1 ) )) (PreH15 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_11 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (((Znth i l 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i l 0) - 97 )) ”
.

Definition count_decompositions_safety_wit_12 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition count_decompositions_safety_wit_13 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_14 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ ((odd + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (odd + 1 )) ”
.

Definition count_decompositions_safety_wit_15 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_16 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ ((odd - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (odd - 1 )) ”
.

Definition count_decompositions_safety_wit_17 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_18 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.undef_seg suffix_odd 0 i )
  **  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd + 1 ))
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> (odd + 1 ))
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition count_decompositions_safety_wit_19 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.undef_seg suffix_odd 0 i )
  **  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd + 1 ))
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> (odd + 1 ))
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_20 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.undef_seg suffix_odd 0 i )
  **  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd - 1 ))
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> (odd - 1 ))
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition count_decompositions_safety_wit_21 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.undef_seg suffix_odd 0 i )
  **  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd - 1 ))
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int  |-> (odd - 1 ))
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_22 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_23 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (0 <= odd)) (PreH4 : (odd <= 26)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH12 : (ZPrefixTable l zz n )) (PreH13 : (SuffixOddTable l ss 0 )) (PreH14 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition count_decompositions_safety_wit_24 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_25 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (j) (0) (p)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_decompositions_safety_wit_26 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (j) (0) (p)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_27 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "at_most" ) ) 27 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_28 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (0 <= odd)) (PreH4 : (odd <= 26)) (PreH5 : (0 <= j)) (PreH6 : (j <= 27)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH12 : (ZPrefixTable l zz n )) (PreH13 : (SuffixOddTable l ss 0 )) (PreH14 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) j 27 )
|--
  “ (27 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 27) ”
.

Definition count_decompositions_safety_wit_29 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) j 27 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_30 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (IntArray.seg ( &( "at_most" ) ) 0 (j + 1 ) ((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) (j + 1 ) 27 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_decompositions_safety_wit_31 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (IntArray.seg ( &( "at_most" ) ) 0 (j + 1 ) ((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) (j + 1 ) 27 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_32 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) j 27 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_33 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  ((( &( "answer" ) )) # Int64  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) j 27 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_decompositions_safety_wit_34 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int64  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "odd" ) )) # Int  |-> 0)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) j 27 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_decompositions_safety_wit_35 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (((Znth (length - 2 ) l 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (length - 2 ) l 0) - 97 )) ”
.

Definition count_decompositions_safety_wit_36 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ ((length - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length - 2 )) ”
.

Definition count_decompositions_safety_wit_37 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_decompositions_safety_wit_38 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition count_decompositions_safety_wit_39 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth (length - 2 ) l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_40 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth (length - 2 ) l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ ((odd + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (odd + 1 )) ”
.

Definition count_decompositions_safety_wit_41 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth (length - 2 ) l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_42 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth (length - 2 ) l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ ((odd - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (odd - 1 )) ”
.

Definition count_decompositions_safety_wit_43 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  ((( &( "c" ) )) # Int  |-> ((Znth (length - 2 ) l 0) - 97 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_44 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (2 <= length)) (PreH4 : (length < n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (((@Zlength Z) (zz)) = n)) (PreH7 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH8 : (((@Zlength Z) (p)) = 26)) (PreH9 : (((@Zlength Z) (a)) = 27)) (PreH10 : (0 <= c)) (PreH11 : (c < 26)) (PreH12 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH13 : (0 <= odd)) (PreH14 : (odd <= 26)) (PreH15 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH16 : (odd <= k)) (PreH17 : (k <= 27)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= ((n * n ) * n ))) (PreH20 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH21 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH22 : (ZPrefixTable l zz n )) (PreH23 : (SuffixOddTable l ss 0 )) (PreH24 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH25 : (PrefixChoiceCounts l a length k )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition count_decompositions_safety_wit_45 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (((Znth k a 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k a 0) + 1 )) ”
) \/
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (((Znth k a 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k a 0) + 1 )) ”
).

Definition count_decompositions_safety_wit_45_split_goal_1 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (((Znth k a 0) + 1 ) <= INT_MAX) ”
.

Definition count_decompositions_safety_wit_45_split_goal_2 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((INT_MIN) <= ((Znth k a 0) + 1 )) ”
.

Definition count_decompositions_safety_wit_46 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_47 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 ((@replace_Znth Z) (k) (((Znth k a 0) + 1 )) (a)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition count_decompositions_safety_wit_48 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 ((@replace_Znth Z) (k) (((Znth k a 0) + 1 )) (a)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_49 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "repeat_end" ) )) # Int  |-> repeat_end)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ False ”
.

Definition count_decompositions_safety_wit_50 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "repeat_end" ) )) # Int  |-> repeat_end)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
) \/
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "repeat_end" ) )) # Int  |-> repeat_end)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
).

Definition count_decompositions_safety_wit_50_split_goal_1 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "repeat_end" ) )) # Int  |-> repeat_end)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= INT64_MAX) ”
.

Definition count_decompositions_safety_wit_50_split_goal_2 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "repeat_end" ) )) # Int  |-> repeat_end)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((INT64_MIN) <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
.

Definition count_decompositions_safety_wit_51 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "repeat_end" ) )) # Int  |-> repeat_end)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth (Znth repeat_end ss 0) a 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((repeat_end + length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (repeat_end + length )) ”
.

Definition count_decompositions_safety_wit_52 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full z n zz )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "repeat_end" ) )) # Int  |-> repeat_end)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth (Znth repeat_end ss 0) a 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((repeat_end + length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (repeat_end + length )) ”
.

Definition count_decompositions_safety_wit_53 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth (Znth repeat_end ss 0) a 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition count_decompositions_safety_wit_54 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth (Znth repeat_end ss 0) a 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_safety_wit_55 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full z n zz )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth (Znth repeat_end ss 0) a 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition count_decompositions_safety_wit_56 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full z n zz )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "suffix_odd" ) )) # Ptr  |-> suffix_odd)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "odd" ) )) # Int  |-> odd)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (Znth (Znth repeat_end ss 0) a 0) ))
  **  (CharArray.full s n l )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_decompositions_entail_wit_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (IntArray.undef_full ( &( "parity" ) ) 26 )
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg ( &( "parity" ) ) 0 26 )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition count_decompositions_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1048576)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition count_decompositions_entail_wit_2 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (IntArray.seg ( &( "parity" ) ) 0 (j + 1 ) ((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "parity" ) ) (j + 1 ) 26 )
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (odd = 0) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 (j + 1 ) ((@repeat_Z Z) (0) ((j + 1 ))) )
  **  (IntArray.undef_seg ( &( "parity" ) ) (j + 1 ) 26 )
) \/
(
forall (l: (@list Z)) (n: Z) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((j + 1 )))) ”
  &&  emp
).

Definition count_decompositions_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((j + 1 ))))
.

Definition count_decompositions_entail_wit_3 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z) (zz: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (zz)) = n)) (PreH3 : (ZPrefixTable l zz n )) (PreH4 : (j >= 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1048576)) (PreH7 : (odd = 0)) (PreH8 : (0 <= j)) (PreH9 : (j <= 26)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (IntArray.undef_seg suffix_odd 0 n )
  **  (((suffix_odd + (n * sizeof(INT)))) # Int  |-> 0)
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
|--
  EX (zz_2: (@list Z))  (ss: (@list Z))  (p: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - (n - 1 ) )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (((n - 1 ) + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss ((n - 1 ) + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (((n - 1 ) + 1 )) (n) (l)) p ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.undef_seg suffix_odd 0 ((n - 1 ) + 1 ) )
  **  (IntArray.seg suffix_odd ((n - 1 ) + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
) \/
(
forall (l: (@list Z)) (n: Z) (suffix_odd: Z) (odd: Z) (j: Z) (zz: (@list Z))  (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (((@Zlength Z) (zz)) = n)) (PreH5 : (ZPrefixTable l zz n )) (PreH6 : (j >= 26)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1048576)) (PreH9 : (odd = 0)) (PreH10 : (0 <= j)) (PreH11 : (j <= 26)) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (((suffix_odd + (n * sizeof(INT)))) # Int  |-> 0)
|--
  EX (ss: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - (n - 1 ) )) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (j)))) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (((n - 1 ) + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss ((n - 1 ) + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (((n - 1 ) + 1 )) (n) (l)) ((@repeat_Z Z) (0) (j)) ) ”
  &&  (IntArray.seg suffix_odd ((n - 1 ) + 1 ) (n + 1 ) ss )
).

Definition count_decompositions_entail_wit_4_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.undef_seg suffix_odd 0 i )
  **  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd + 1 ))
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (0 <= (odd + 1 )) ”
  &&  “ ((odd + 1 ) <= 26) ”
  &&  “ ((odd + 1 ) = (OddCharacters (((@sublist Z) (((i - 1 ) + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 ((i - 1 ) + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (((i - 1 ) + 1 )) (n) (l)) p_2 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.undef_seg suffix_odd 0 ((i - 1 ) + 1 ) )
  **  (IntArray.seg suffix_odd ((i - 1 ) + 1 ) (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : ((odd + 1 ) <= INT_MAX)) (PreH2 : ((odd + 1 ) >= INT_MIN)) (PreH3 : (i >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n - i ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= 26)) (PreH14 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz n )) (PreH17 : (SuffixOddTable l ss (i + 1 ) )) (PreH18 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH19 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd + 1 ))
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  EX (ss_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)))) = 26) ”
  &&  “ (0 <= (odd + 1 )) ”
  &&  “ ((odd + 1 ) <= 26) ”
  &&  “ ((odd + 1 ) = (OddCharacters (((@sublist Z) (((i - 1 ) + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss_2 ((i - 1 ) + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (((i - 1 ) + 1 )) (n) (l)) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) ) ”
  &&  (IntArray.seg suffix_odd ((i - 1 ) + 1 ) (n + 1 ) ss_2 )
).

Definition count_decompositions_entail_wit_4_2 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.undef_seg suffix_odd 0 i )
  **  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd - 1 ))
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (0 <= (odd - 1 )) ”
  &&  “ ((odd - 1 ) <= 26) ”
  &&  “ ((odd - 1 ) = (OddCharacters (((@sublist Z) (((i - 1 ) + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 ((i - 1 ) + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (((i - 1 ) + 1 )) (n) (l)) p_2 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.undef_seg suffix_odd 0 ((i - 1 ) + 1 ) )
  **  (IntArray.seg suffix_odd ((i - 1 ) + 1 ) (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : ((odd - 1 ) <= INT_MAX)) (PreH2 : ((odd - 1 ) >= INT_MIN)) (PreH3 : (i >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n - i ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= 26)) (PreH14 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH16 : (ZPrefixTable l zz n )) (PreH17 : (SuffixOddTable l ss (i + 1 ) )) (PreH18 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH19 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (((suffix_odd + (i * sizeof(INT)))) # Int  |-> (odd - 1 ))
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  EX (ss_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n - (i - 1 ) )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)))) = 26) ”
  &&  “ (0 <= (odd - 1 )) ”
  &&  “ ((odd - 1 ) <= 26) ”
  &&  “ ((odd - 1 ) = (OddCharacters (((@sublist Z) (((i - 1 ) + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss_2 ((i - 1 ) + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (((i - 1 ) + 1 )) (n) (l)) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) ) ”
  &&  (IntArray.seg suffix_odd ((i - 1 ) + 1 ) (n + 1 ) ss_2 )
).

Definition count_decompositions_entail_wit_5 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 0)) -> ((Znth c p_2 0) = 0)) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  EX (ss_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 0)) -> ((Znth c p 0) = 0)) ”
  &&  (IntArray.full suffix_odd (n + 1 ) ss_2 )
).

Definition count_decompositions_entail_wit_6 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (j) (0) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (j + 1 ))) -> ((Znth c p_2 0) = 0)) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  TT && emp 
|--
  “ forall (c : Z), (((0 <= c) /\ (c < (j + 1 ))) -> ((Znth c ((@replace_Znth Z) (j) (0) (p)) 0) = 0)) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (j) (0) (p)))) = 26) ”
  &&  emp
).

Definition count_decompositions_entail_wit_6_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  forall (c : Z), (((0 <= c) /\ (c < (j + 1 ))) -> ((Znth c ((@replace_Znth Z) (j) (0) (p)) 0) = 0))
.

Definition count_decompositions_entail_wit_6_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  (((@Zlength Z) (((@replace_Znth Z) (j) (0) (p)))) = 26)
.

Definition count_decompositions_entail_wit_7 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  (IntArray.undef_full ( &( "at_most" ) ) 27 )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 27) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p_2 0) = 0)) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.seg ( &( "at_most" ) ) 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) 0 27 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  TT && emp 
|--
  “ forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0)) ”
  &&  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition count_decompositions_entail_wit_7_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))
.

Definition count_decompositions_entail_wit_7_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition count_decompositions_entail_wit_8 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (IntArray.seg ( &( "at_most" ) ) 0 (j + 1 ) ((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) (j + 1 ) 27 )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 27) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p_2 0) = 0)) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.seg ( &( "at_most" ) ) 0 (j + 1 ) ((@repeat_Z Z) (0) ((j + 1 ))) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) (j + 1 ) 27 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((j + 1 )))) ”
  &&  emp
).

Definition count_decompositions_entail_wit_8_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (((@app Z) (((@repeat_Z Z) (0) (j))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((j + 1 ))))
.

Definition count_decompositions_entail_wit_9 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) j 27 )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (0 = (OddCharacters (((@sublist Z) (0) ((2 - 2 )) (l))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n * n ) * n )) ”
  &&  “ (0 = (CompletedDecompositions (l) (2) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((2 - 2 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a (2 - 1 ) 27 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  TT && emp 
|--
  “ (PrefixChoiceCounts l ((@repeat_Z Z) (0) (j)) (2 - 1 ) 27 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((2 - 2 )) (l)) p ) ”
  &&  “ (0 = (CompletedDecompositions (l) (2) (0))) ”
  &&  “ (0 = (OddCharacters (((@sublist Z) (0) ((2 - 2 )) (l))))) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (j)))) = 27) ”
  &&  emp
).

Definition count_decompositions_entail_wit_9_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (PrefixChoiceCounts l ((@repeat_Z Z) (0) (j)) (2 - 1 ) 27 )
.

Definition count_decompositions_entail_wit_9_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (CharacterParities ((@sublist Z) (0) ((2 - 2 )) (l)) p )
.

Definition count_decompositions_entail_wit_9_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (0 = (CompletedDecompositions (l) (2) (0)))
.

Definition count_decompositions_entail_wit_9_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (0 = (OddCharacters (((@sublist Z) (0) ((2 - 2 )) (l)))))
.

Definition count_decompositions_entail_wit_9_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j >= 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (((@Zlength Z) (((@repeat_Z Z) (0) (j)))) = 27)
.

Definition count_decompositions_entail_wit_10_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a_2)) = 27) ”
  &&  “ (0 <= ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (((Znth (length - 2 ) l 0) - 97 ) < 26) ”
  &&  “ (((Znth (length - 2 ) l 0) - 97 ) = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= (odd + 1 )) ”
  &&  “ ((odd + 1 ) <= 26) ”
  &&  “ ((odd + 1 ) = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ ((odd + 1 ) <= (odd + 1 )) ”
  &&  “ ((odd + 1 ) <= 27) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a_2 length (odd + 1 ) ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  TT && emp 
|--
  “ (PrefixChoiceCounts l a length (odd + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) ) ”
  &&  “ ((odd + 1 ) = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ ((odd + 1 ) <= 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)))) = 26) ”
  &&  emp
).

Definition count_decompositions_entail_wit_10_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (PrefixChoiceCounts l a length (odd + 1 ) )
.

Definition count_decompositions_entail_wit_10_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
.

Definition count_decompositions_entail_wit_10_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  ((odd + 1 ) = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))
.

Definition count_decompositions_entail_wit_10_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  ((odd + 1 ) <= 26)
.

Definition count_decompositions_entail_wit_10_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)))) = 26)
.

Definition count_decompositions_entail_wit_10_2 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a_2)) = 27) ”
  &&  “ (0 <= ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (((Znth (length - 2 ) l 0) - 97 ) < 26) ”
  &&  “ (((Znth (length - 2 ) l 0) - 97 ) = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= (odd - 1 )) ”
  &&  “ ((odd - 1 ) <= 26) ”
  &&  “ ((odd - 1 ) = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ ((odd - 1 ) <= (odd - 1 )) ”
  &&  “ ((odd - 1 ) <= 27) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a_2 length (odd - 1 ) ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  TT && emp 
|--
  “ (PrefixChoiceCounts l a length (odd - 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) ) ”
  &&  “ ((odd - 1 ) = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (0 <= (odd - 1 )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)))) = 26) ”
  &&  emp
).

Definition count_decompositions_entail_wit_10_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (PrefixChoiceCounts l a length (odd - 1 ) )
.

Definition count_decompositions_entail_wit_10_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
.

Definition count_decompositions_entail_wit_10_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  ((odd - 1 ) = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))
.

Definition count_decompositions_entail_wit_10_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (0 <= (odd - 1 ))
.

Definition count_decompositions_entail_wit_10_2_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )) (PreH22 : ((Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)))) = 26)
.

Definition count_decompositions_entail_wit_11 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 ((@replace_Znth Z) (k) (((Znth k a 0) + 1 )) (a)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a_2)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (odd <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= 27) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a_2 length (k + 1 ) ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  TT && emp 
|--
  “ (PrefixChoiceCounts l ((@replace_Znth Z) (k) (((Znth k a 0) + 1 )) (a)) length (k + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (k) (((Znth k a 0) + 1 )) (a)))) = 27) ”
  &&  emp
).

Definition count_decompositions_entail_wit_11_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (PrefixChoiceCounts l ((@replace_Znth Z) (k) (((Znth k a 0) + 1 )) (a)) length (k + 1 ) )
.

Definition count_decompositions_entail_wit_11_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (((@Zlength Z) (((@replace_Znth Z) (k) (((Znth k a 0) + 1 )) (a)))) = 27)
.

Definition count_decompositions_entail_wit_12 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k > 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a_2)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (length <= length) ”
  &&  “ (length < n) ”
  &&  “ (RepeatedPrefix l length length ) ”
  &&  “ (0 <= (Znth length ss_2 0)) ”
  &&  “ ((Znth length ss_2 0) <= 26) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (length))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a_2 length 27 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k > 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  TT && emp 
|--
  “ (PrefixChoiceCounts l a length 27 ) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (length))) ”
  &&  “ ((Znth length ss 0) <= 26) ”
  &&  “ (0 <= (Znth length ss 0)) ”
  &&  “ (RepeatedPrefix l length length ) ”
  &&  emp
).

Definition count_decompositions_entail_wit_12_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k > 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (PrefixChoiceCounts l a length 27 )
.

Definition count_decompositions_entail_wit_12_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k > 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (answer = (CompletedDecompositions (l) (length) (length)))
.

Definition count_decompositions_entail_wit_12_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k > 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  ((Znth length ss 0) <= 26)
.

Definition count_decompositions_entail_wit_12_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k > 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (0 <= (Znth length ss 0))
.

Definition count_decompositions_entail_wit_12_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k > 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (RepeatedPrefix l length length )
.

Definition count_decompositions_entail_wit_13 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full z n zz )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a_2)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (length <= (repeat_end + length )) ”
  &&  “ ((repeat_end + length ) < n) ”
  &&  “ (RepeatedPrefix l length (repeat_end + length ) ) ”
  &&  “ (0 <= (Znth (repeat_end + length ) ss_2 0)) ”
  &&  “ ((Znth (repeat_end + length ) ss_2 0) <= 26) ”
  &&  “ (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n )) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) (length) ((repeat_end + length )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a_2 length 27 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  TT && emp 
|--
  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) (length) ((repeat_end + length )))) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n )) ”
  &&  “ (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
  &&  “ ((Znth (repeat_end + length ) ss 0) <= 26) ”
  &&  “ (0 <= (Znth (repeat_end + length ) ss 0)) ”
  &&  “ (RepeatedPrefix l length (repeat_end + length ) ) ”
  &&  emp
).

Definition count_decompositions_entail_wit_13_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) (length) ((repeat_end + length ))))
.

Definition count_decompositions_entail_wit_13_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n ))
.

Definition count_decompositions_entail_wit_13_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) ))
.

Definition count_decompositions_entail_wit_13_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  ((Znth (repeat_end + length ) ss 0) <= 26)
.

Definition count_decompositions_entail_wit_13_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (0 <= (Znth (repeat_end + length ) ss 0))
.

Definition count_decompositions_entail_wit_13_split_goal_6 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) >= length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (RepeatedPrefix l length (repeat_end + length ) )
.

Definition count_decompositions_entail_wit_14_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= (length + 1 )) ”
  &&  “ ((length + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a_2)) = 27) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) (((length + 1 ) - 2 )) (l))))) ”
  &&  “ (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n )) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) ((length + 1 )) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) (((length + 1 ) - 2 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a_2 ((length + 1 ) - 1 ) 27 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  TT && emp 
|--
  “ (PrefixChoiceCounts l a ((length + 1 ) - 1 ) 27 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) (((length + 1 ) - 2 )) (l)) p ) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) ((length + 1 )) (0))) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n )) ”
  &&  “ (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) (((length + 1 ) - 2 )) (l))))) ”
  &&  emp
).

Definition count_decompositions_entail_wit_14_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (PrefixChoiceCounts l a ((length + 1 ) - 1 ) 27 )
.

Definition count_decompositions_entail_wit_14_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (CharacterParities ((@sublist Z) (0) (((length + 1 ) - 2 )) (l)) p )
.

Definition count_decompositions_entail_wit_14_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) ((length + 1 )) (0)))
.

Definition count_decompositions_entail_wit_14_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n ))
.

Definition count_decompositions_entail_wit_14_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) ))
.

Definition count_decompositions_entail_wit_14_1_split_goal_6 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) >= n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (odd = (OddCharacters (((@sublist Z) (0) (((length + 1 ) - 2 )) (l)))))
.

Definition count_decompositions_entail_wit_14_2 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full z n zz )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z))  (p_2: (@list Z))  (a_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= (length + 1 )) ”
  &&  “ ((length + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p_2)) = 26) ”
  &&  “ (((@Zlength Z) (a_2)) = 27) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) (((length + 1 ) - 2 )) (l))))) ”
  &&  “ (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n )) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) ((length + 1 )) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz_2 n ) ”
  &&  “ (SuffixOddTable l ss_2 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) (((length + 1 ) - 2 )) (l)) p_2 ) ”
  &&  “ (PrefixChoiceCounts l a_2 ((length + 1 ) - 1 ) 27 ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
  **  (IntArray.full ( &( "parity" ) ) 26 p_2 )
  **  (IntArray.full ( &( "at_most" ) ) 27 a_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  TT && emp 
|--
  “ (PrefixChoiceCounts l a ((length + 1 ) - 1 ) 27 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) (((length + 1 ) - 2 )) (l)) p ) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) ((length + 1 )) (0))) ”
  &&  “ ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n )) ”
  &&  “ (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) )) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) (((length + 1 ) - 2 )) (l))))) ”
  &&  emp
).

Definition count_decompositions_entail_wit_14_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (PrefixChoiceCounts l a ((length + 1 ) - 1 ) 27 )
.

Definition count_decompositions_entail_wit_14_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (CharacterParities ((@sublist Z) (0) (((length + 1 ) - 2 )) (l)) p )
.

Definition count_decompositions_entail_wit_14_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  ((answer + (Znth (Znth repeat_end ss 0) a 0) ) = (CompletedDecompositions (l) ((length + 1 )) (0)))
.

Definition count_decompositions_entail_wit_14_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  ((answer + (Znth (Znth repeat_end ss 0) a 0) ) <= ((n * n ) * n ))
.

Definition count_decompositions_entail_wit_14_2_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (0 <= (answer + (Znth (Znth repeat_end ss 0) a 0) ))
.

Definition count_decompositions_entail_wit_14_2_split_goal_6 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((Znth repeat_end zz 0) < length)) (PreH2 : ((repeat_end + length ) < n)) (PreH3 : (repeat_end < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1048576)) (PreH6 : (2 <= length)) (PreH7 : (length < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : (((@Zlength Z) (a)) = 27)) (PreH13 : (0 <= c)) (PreH14 : (c < 26)) (PreH15 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH16 : (0 <= odd)) (PreH17 : (odd <= 26)) (PreH18 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH19 : (length <= repeat_end)) (PreH20 : (repeat_end < n)) (PreH21 : (RepeatedPrefix l length repeat_end )) (PreH22 : (0 <= (Znth repeat_end ss 0))) (PreH23 : ((Znth repeat_end ss 0) <= 26)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= ((n * n ) * n ))) (PreH26 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH28 : (ZPrefixTable l zz n )) (PreH29 : (SuffixOddTable l ss 0 )) (PreH30 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH31 : (PrefixChoiceCounts l a length 27 )),
  (odd = (OddCharacters (((@sublist Z) (0) (((length + 1 ) - 2 )) (l)))))
.

Definition count_decompositions_return_wit_1 :=
(
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
|--
  EX (zz_2: (@list Z))  (ss_2: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz_2)) = n) ”
  &&  “ (((@Zlength Z) (ss_2)) = (n + 1 )) ”
  &&  “ (StringMatchingSpec l answer ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz_2 )
  **  (IntArray.full suffix_odd (n + 1 ) ss_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  TT && emp 
|--
  “ (StringMatchingSpec l answer ) ”
  &&  emp
).

Definition count_decompositions_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (StringMatchingSpec l answer )
.

Definition count_decompositions_partial_solve_wit_1 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "parity" ) ) j 26 )
|--
  “ (j < 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (odd = 0) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (((( &( "parity" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "parity" ) ) (j + 1 ) 26 )
  **  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
.

Definition count_decompositions_partial_solve_wit_2 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z)  (PreH1 : (j >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (odd = 0)) (PreH5 : (0 <= j)) (PreH6 : (j <= 26)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "parity" ) ) j 26 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (j >= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (odd = 0) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
.

Definition count_decompositions_partial_solve_wit_3 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (odd: Z) (j: Z) (zz: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (zz)) = n)) (PreH3 : (ZPrefixTable l zz n )) (PreH4 : (j >= 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1048576)) (PreH7 : (odd = 0)) (PreH8 : (0 <= j)) (PreH9 : (j <= 26)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
|--
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (j >= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (odd = 0) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (((suffix_odd + (n * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i suffix_odd n 0 (n + 1 ) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.seg ( &( "parity" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
.

Definition count_decompositions_partial_solve_wit_4 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - i )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss (i + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i l 0))
  **  (CharArray.missing_i s i 0 n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
.

Definition count_decompositions_partial_solve_wit_5 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - i )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss (i + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p ) ”
  &&  (((( &( "parity" ) ) + (((Znth i l 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i l 0) - 97 ) p 0))
  **  (IntArray.missing_i ( &( "parity" ) ) ((Znth i l 0) - 97 ) 0 26 p )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
.

Definition count_decompositions_partial_solve_wit_6 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - i )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss (i + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p ) ”
  &&  (((( &( "parity" ) ) + (((Znth i l 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "parity" ) ) ((Znth i l 0) - 97 ) 0 26 p )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
.

Definition count_decompositions_partial_solve_wit_7 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - i )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss (i + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p ) ”
  &&  (((( &( "parity" ) ) + (((Znth i l 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0))
  **  (IntArray.missing_i ( &( "parity" ) ) ((Znth i l 0) - 97 ) 0 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
.

Definition count_decompositions_partial_solve_wit_8 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - i )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss (i + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p ) ”
  &&  “ ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) <> 0) ”
  &&  (((suffix_odd + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i suffix_odd i 0 (i + 1 ) )
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
.

Definition count_decompositions_partial_solve_wit_9 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (i: Z) (odd: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : ((-1) <= i)) (PreH5 : (i < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n - i ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (0 <= odd)) (PreH11 : (odd <= 26)) (PreH12 : (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l)))))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH14 : (ZPrefixTable l zz n )) (PreH15 : (SuffixOddTable l ss (i + 1 ) )) (PreH16 : (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p )) (PreH17 : ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0)),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.undef_seg suffix_odd 0 (i + 1 ) )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
|--
  “ (i >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n - i )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss (i + 1 ) ) ”
  &&  “ (CharacterParities ((@sublist Z) ((i + 1 )) (n) (l)) p ) ”
  &&  “ ((Znth ((Znth i l 0) - 97 ) ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) 0) = 0) ”
  &&  (((suffix_odd + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i suffix_odd i 0 (i + 1 ) )
  **  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth i l 0) - 97 )) ((Z.lxor (Znth ((Znth i l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.seg suffix_odd (i + 1 ) (n + 1 ) ss )
.

Definition count_decompositions_partial_solve_wit_10 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 26)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0))),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (j < 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 26) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < j)) -> ((Znth c p 0) = 0)) ”
  &&  (((( &( "parity" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "parity" ) ) j 0 26 p )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
.

Definition count_decompositions_partial_solve_wit_11 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (odd: Z) (j: Z)  (PreH1 : (j < 27)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (0 <= odd)) (PreH5 : (odd <= 26)) (PreH6 : (0 <= j)) (PreH7 : (j <= 27)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (zz)) = n)) (PreH10 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH11 : (((@Zlength Z) (p)) = 26)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH13 : (ZPrefixTable l zz n )) (PreH14 : (SuffixOddTable l ss 0 )) (PreH15 : forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0))),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
  **  (IntArray.undef_seg ( &( "at_most" ) ) j 27 )
|--
  “ (j < 27) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 27) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 26)) -> ((Znth c p 0) = 0)) ”
  &&  (((( &( "at_most" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "at_most" ) ) (j + 1 ) 27 )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.seg ( &( "at_most" ) ) 0 j ((@repeat_Z Z) (0) (j)) )
.

Definition count_decompositions_partial_solve_wit_12 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (length < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l))))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a (length - 1 ) 27 ) ”
  &&  (((s + ((length - 2 ) * sizeof(CHAR)))) # Char  |-> (Znth (length - 2 ) l 0))
  **  (CharArray.missing_i s (length - 2 ) 0 n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
.

Definition count_decompositions_partial_solve_wit_13 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (length < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l))))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a (length - 1 ) 27 ) ”
  &&  (((( &( "parity" ) ) + (((Znth (length - 2 ) l 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0))
  **  (IntArray.missing_i ( &( "parity" ) ) ((Znth (length - 2 ) l 0) - 97 ) 0 26 p )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
.

Definition count_decompositions_partial_solve_wit_14 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (length < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l))))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a (length - 1 ) 27 ) ”
  &&  (((( &( "parity" ) ) + (((Znth (length - 2 ) l 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "parity" ) ) ((Znth (length - 2 ) l 0) - 97 ) 0 26 p )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
.

Definition count_decompositions_partial_solve_wit_15 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (odd: Z) (answer: Z)  (PreH1 : (length < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length <= (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= odd)) (PreH12 : (odd <= 26)) (PreH13 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l)))))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= ((n * n ) * n ))) (PreH16 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH18 : (ZPrefixTable l zz n )) (PreH19 : (SuffixOddTable l ss 0 )) (PreH20 : (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p )) (PreH21 : (PrefixChoiceCounts l a (length - 1 ) 27 )),
  (IntArray.full ( &( "parity" ) ) 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (length < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 2 )) (l))))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 2 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a (length - 1 ) 27 ) ”
  &&  (((( &( "parity" ) ) + (((Znth (length - 2 ) l 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth (length - 2 ) l 0) - 97 ) ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) 0))
  **  (IntArray.missing_i ( &( "parity" ) ) ((Znth (length - 2 ) l 0) - 97 ) 0 26 ((@replace_Znth Z) (((Znth (length - 2 ) l 0) - 97 )) ((Z.lxor (Znth ((Znth (length - 2 ) l 0) - 97 ) p 0) 1)) (p)) )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
.

Definition count_decompositions_partial_solve_wit_16 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (k <= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (odd <= k) ”
  &&  “ (k <= 27) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a length k ) ”
  &&  (((( &( "at_most" ) ) + (k * sizeof(INT)))) # Int  |-> (Znth k a 0))
  **  (IntArray.missing_i ( &( "at_most" ) ) k 0 27 a )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
.

Definition count_decompositions_partial_solve_wit_17 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (k: Z) (answer: Z)  (PreH1 : (k <= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (odd <= k)) (PreH18 : (k <= 27)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((n * n ) * n ))) (PreH21 : (answer = (CompletedDecompositions (l) (length) (0)))) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH23 : (ZPrefixTable l zz n )) (PreH24 : (SuffixOddTable l ss 0 )) (PreH25 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH26 : (PrefixChoiceCounts l a length k )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ (k <= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (odd <= k) ”
  &&  “ (k <= 27) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a length k ) ”
  &&  (((( &( "at_most" ) ) + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "at_most" ) ) k 0 27 a )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
.

Definition count_decompositions_partial_solve_wit_18 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (repeat_end < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (length <= repeat_end) ”
  &&  “ (repeat_end < n) ”
  &&  “ (RepeatedPrefix l length repeat_end ) ”
  &&  “ (0 <= (Znth repeat_end ss 0)) ”
  &&  “ ((Znth repeat_end ss 0) <= 26) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (repeat_end))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a length 27 ) ”
  &&  (((suffix_odd + (repeat_end * sizeof(INT)))) # Int  |-> (Znth repeat_end ss 0))
  **  (IntArray.missing_i suffix_odd repeat_end 0 (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
.

Definition count_decompositions_partial_solve_wit_19 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : (repeat_end < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1048576)) (PreH4 : (2 <= length)) (PreH5 : (length < n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (zz)) = n)) (PreH8 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (p)) = 26)) (PreH10 : (((@Zlength Z) (a)) = 27)) (PreH11 : (0 <= c)) (PreH12 : (c < 26)) (PreH13 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH14 : (0 <= odd)) (PreH15 : (odd <= 26)) (PreH16 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH17 : (length <= repeat_end)) (PreH18 : (repeat_end < n)) (PreH19 : (RepeatedPrefix l length repeat_end )) (PreH20 : (0 <= (Znth repeat_end ss 0))) (PreH21 : ((Znth repeat_end ss 0) <= 26)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= ((n * n ) * n ))) (PreH24 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH25 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH26 : (ZPrefixTable l zz n )) (PreH27 : (SuffixOddTable l ss 0 )) (PreH28 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH29 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
|--
  “ (repeat_end < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (length <= repeat_end) ”
  &&  “ (repeat_end < n) ”
  &&  “ (RepeatedPrefix l length repeat_end ) ”
  &&  “ (0 <= (Znth repeat_end ss 0)) ”
  &&  “ ((Znth repeat_end ss 0) <= 26) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (repeat_end))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a length 27 ) ”
  &&  (((( &( "at_most" ) ) + ((Znth repeat_end ss 0) * sizeof(INT)))) # Int  |-> (Znth (Znth repeat_end ss 0) a 0))
  **  (IntArray.missing_i ( &( "at_most" ) ) (Znth repeat_end ss 0) 0 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
.

Definition count_decompositions_partial_solve_wit_20 :=
forall (l: (@list Z)) (s: Z) (n: Z) (z: Z) (suffix_odd: Z) (zz: (@list Z)) (ss: (@list Z)) (p: (@list Z)) (a: (@list Z)) (length: Z) (c: Z) (odd: Z) (repeat_end: Z) (answer: Z)  (PreH1 : ((repeat_end + length ) < n)) (PreH2 : (repeat_end < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1048576)) (PreH5 : (2 <= length)) (PreH6 : (length < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (zz)) = n)) (PreH9 : (((@Zlength Z) (ss)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (p)) = 26)) (PreH11 : (((@Zlength Z) (a)) = 27)) (PreH12 : (0 <= c)) (PreH13 : (c < 26)) (PreH14 : (c = ((Znth (length - 2 ) l 0) - 97 ))) (PreH15 : (0 <= odd)) (PreH16 : (odd <= 26)) (PreH17 : (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l)))))) (PreH18 : (length <= repeat_end)) (PreH19 : (repeat_end < n)) (PreH20 : (RepeatedPrefix l length repeat_end )) (PreH21 : (0 <= (Znth repeat_end ss 0))) (PreH22 : ((Znth repeat_end ss 0) <= 26)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= ((n * n ) * n ))) (PreH25 : (answer = (CompletedDecompositions (l) (length) (repeat_end)))) (PreH26 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122)))) (PreH27 : (ZPrefixTable l zz n )) (PreH28 : (SuffixOddTable l ss 0 )) (PreH29 : (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p )) (PreH30 : (PrefixChoiceCounts l a length 27 )),
  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
|--
  “ ((repeat_end + length ) < n) ”
  &&  “ (repeat_end < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (2 <= length) ”
  &&  “ (length < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (p)) = 26) ”
  &&  “ (((@Zlength Z) (a)) = 27) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (c = ((Znth (length - 2 ) l 0) - 97 )) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= 26) ”
  &&  “ (odd = (OddCharacters (((@sublist Z) (0) ((length - 1 )) (l))))) ”
  &&  “ (length <= repeat_end) ”
  &&  “ (repeat_end < n) ”
  &&  “ (RepeatedPrefix l length repeat_end ) ”
  &&  “ (0 <= (Znth repeat_end ss 0)) ”
  &&  “ ((Znth repeat_end ss 0) <= 26) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((n * n ) * n )) ”
  &&  “ (answer = (CompletedDecompositions (l) (length) (repeat_end))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  “ (SuffixOddTable l ss 0 ) ”
  &&  “ (CharacterParities ((@sublist Z) (0) ((length - 1 )) (l)) p ) ”
  &&  “ (PrefixChoiceCounts l a length 27 ) ”
  &&  (((z + (repeat_end * sizeof(INT)))) # Int  |-> (Znth repeat_end zz 0))
  **  (IntArray.missing_i z repeat_end 0 n zz )
  **  (IntArray.full ( &( "at_most" ) ) 27 a )
  **  (IntArray.full suffix_odd (n + 1 ) ss )
  **  (CharArray.full s n l )
  **  (IntArray.full ( &( "parity" ) ) 26 p )
.

Module Type VC_Correct.

Include common_Strategy_Correct.
Include int_array_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_build_z_safety_wit_1 : build_z_safety_wit_1.
Axiom proof_of_build_z_safety_wit_2 : build_z_safety_wit_2.
Axiom proof_of_build_z_safety_wit_3 : build_z_safety_wit_3.
Axiom proof_of_build_z_safety_wit_4 : build_z_safety_wit_4.
Axiom proof_of_build_z_safety_wit_5 : build_z_safety_wit_5.
Axiom proof_of_build_z_safety_wit_6 : build_z_safety_wit_6.
Axiom proof_of_build_z_safety_wit_7 : build_z_safety_wit_7.
Axiom proof_of_build_z_safety_wit_8 : build_z_safety_wit_8.
Axiom proof_of_build_z_safety_wit_9 : build_z_safety_wit_9.
Axiom proof_of_build_z_safety_wit_10 : build_z_safety_wit_10.
Axiom proof_of_build_z_safety_wit_11 : build_z_safety_wit_11.
Axiom proof_of_build_z_safety_wit_12 : build_z_safety_wit_12.
Axiom proof_of_build_z_safety_wit_13 : build_z_safety_wit_13.
Axiom proof_of_build_z_safety_wit_14 : build_z_safety_wit_14.
Axiom proof_of_build_z_safety_wit_15 : build_z_safety_wit_15.
Axiom proof_of_build_z_safety_wit_16 : build_z_safety_wit_16.
Axiom proof_of_build_z_safety_wit_17 : build_z_safety_wit_17.
Axiom proof_of_build_z_safety_wit_18 : build_z_safety_wit_18.
Axiom proof_of_build_z_safety_wit_19 : build_z_safety_wit_19.
Axiom proof_of_build_z_safety_wit_20 : build_z_safety_wit_20.
Axiom proof_of_build_z_safety_wit_21 : build_z_safety_wit_21.
Axiom proof_of_build_z_safety_wit_22 : build_z_safety_wit_22.
Axiom proof_of_build_z_safety_wit_23 : build_z_safety_wit_23.
Axiom proof_of_build_z_safety_wit_24 : build_z_safety_wit_24.
Axiom proof_of_build_z_entail_wit_1 : build_z_entail_wit_1.
Axiom proof_of_build_z_entail_wit_2_1 : build_z_entail_wit_2_1.
Axiom proof_of_build_z_entail_wit_2_2 : build_z_entail_wit_2_2.
Axiom proof_of_build_z_entail_wit_2_3 : build_z_entail_wit_2_3.
Axiom proof_of_build_z_entail_wit_3 : build_z_entail_wit_3.
Axiom proof_of_build_z_entail_wit_4_1 : build_z_entail_wit_4_1.
Axiom proof_of_build_z_entail_wit_4_2 : build_z_entail_wit_4_2.
Axiom proof_of_build_z_entail_wit_4_3 : build_z_entail_wit_4_3.
Axiom proof_of_build_z_entail_wit_4_4 : build_z_entail_wit_4_4.
Axiom proof_of_build_z_return_wit_1 : build_z_return_wit_1.
Axiom proof_of_build_z_partial_solve_wit_1 : build_z_partial_solve_wit_1.
Axiom proof_of_build_z_partial_solve_wit_2 : build_z_partial_solve_wit_2.
Axiom proof_of_build_z_partial_solve_wit_3 : build_z_partial_solve_wit_3.
Axiom proof_of_build_z_partial_solve_wit_4 : build_z_partial_solve_wit_4.
Axiom proof_of_build_z_partial_solve_wit_5 : build_z_partial_solve_wit_5.
Axiom proof_of_build_z_partial_solve_wit_6 : build_z_partial_solve_wit_6.
Axiom proof_of_build_z_partial_solve_wit_7 : build_z_partial_solve_wit_7.
Axiom proof_of_build_z_partial_solve_wit_8 : build_z_partial_solve_wit_8.
Axiom proof_of_build_z_partial_solve_wit_9 : build_z_partial_solve_wit_9.
Axiom proof_of_build_z_partial_solve_wit_10 : build_z_partial_solve_wit_10.
Axiom proof_of_build_z_partial_solve_wit_11 : build_z_partial_solve_wit_11.
Axiom proof_of_build_z_partial_solve_wit_12 : build_z_partial_solve_wit_12.
Axiom proof_of_build_z_partial_solve_wit_13 : build_z_partial_solve_wit_13.
Axiom proof_of_build_z_partial_solve_wit_14 : build_z_partial_solve_wit_14.
Axiom proof_of_build_z_partial_solve_wit_15 : build_z_partial_solve_wit_15.
Axiom proof_of_build_z_partial_solve_wit_16 : build_z_partial_solve_wit_16.
Axiom proof_of_build_z_partial_solve_wit_17 : build_z_partial_solve_wit_17.
Axiom proof_of_count_decompositions_safety_wit_1 : count_decompositions_safety_wit_1.
Axiom proof_of_count_decompositions_safety_wit_2 : count_decompositions_safety_wit_2.
Axiom proof_of_count_decompositions_safety_wit_3 : count_decompositions_safety_wit_3.
Axiom proof_of_count_decompositions_safety_wit_4 : count_decompositions_safety_wit_4.
Axiom proof_of_count_decompositions_safety_wit_5 : count_decompositions_safety_wit_5.
Axiom proof_of_count_decompositions_safety_wit_6 : count_decompositions_safety_wit_6.
Axiom proof_of_count_decompositions_safety_wit_7 : count_decompositions_safety_wit_7.
Axiom proof_of_count_decompositions_safety_wit_8 : count_decompositions_safety_wit_8.
Axiom proof_of_count_decompositions_safety_wit_9 : count_decompositions_safety_wit_9.
Axiom proof_of_count_decompositions_safety_wit_10 : count_decompositions_safety_wit_10.
Axiom proof_of_count_decompositions_safety_wit_11 : count_decompositions_safety_wit_11.
Axiom proof_of_count_decompositions_safety_wit_12 : count_decompositions_safety_wit_12.
Axiom proof_of_count_decompositions_safety_wit_13 : count_decompositions_safety_wit_13.
Axiom proof_of_count_decompositions_safety_wit_14 : count_decompositions_safety_wit_14.
Axiom proof_of_count_decompositions_safety_wit_15 : count_decompositions_safety_wit_15.
Axiom proof_of_count_decompositions_safety_wit_16 : count_decompositions_safety_wit_16.
Axiom proof_of_count_decompositions_safety_wit_17 : count_decompositions_safety_wit_17.
Axiom proof_of_count_decompositions_safety_wit_18 : count_decompositions_safety_wit_18.
Axiom proof_of_count_decompositions_safety_wit_19 : count_decompositions_safety_wit_19.
Axiom proof_of_count_decompositions_safety_wit_20 : count_decompositions_safety_wit_20.
Axiom proof_of_count_decompositions_safety_wit_21 : count_decompositions_safety_wit_21.
Axiom proof_of_count_decompositions_safety_wit_22 : count_decompositions_safety_wit_22.
Axiom proof_of_count_decompositions_safety_wit_23 : count_decompositions_safety_wit_23.
Axiom proof_of_count_decompositions_safety_wit_24 : count_decompositions_safety_wit_24.
Axiom proof_of_count_decompositions_safety_wit_25 : count_decompositions_safety_wit_25.
Axiom proof_of_count_decompositions_safety_wit_26 : count_decompositions_safety_wit_26.
Axiom proof_of_count_decompositions_safety_wit_27 : count_decompositions_safety_wit_27.
Axiom proof_of_count_decompositions_safety_wit_28 : count_decompositions_safety_wit_28.
Axiom proof_of_count_decompositions_safety_wit_29 : count_decompositions_safety_wit_29.
Axiom proof_of_count_decompositions_safety_wit_30 : count_decompositions_safety_wit_30.
Axiom proof_of_count_decompositions_safety_wit_31 : count_decompositions_safety_wit_31.
Axiom proof_of_count_decompositions_safety_wit_32 : count_decompositions_safety_wit_32.
Axiom proof_of_count_decompositions_safety_wit_33 : count_decompositions_safety_wit_33.
Axiom proof_of_count_decompositions_safety_wit_34 : count_decompositions_safety_wit_34.
Axiom proof_of_count_decompositions_safety_wit_35 : count_decompositions_safety_wit_35.
Axiom proof_of_count_decompositions_safety_wit_36 : count_decompositions_safety_wit_36.
Axiom proof_of_count_decompositions_safety_wit_37 : count_decompositions_safety_wit_37.
Axiom proof_of_count_decompositions_safety_wit_38 : count_decompositions_safety_wit_38.
Axiom proof_of_count_decompositions_safety_wit_39 : count_decompositions_safety_wit_39.
Axiom proof_of_count_decompositions_safety_wit_40 : count_decompositions_safety_wit_40.
Axiom proof_of_count_decompositions_safety_wit_41 : count_decompositions_safety_wit_41.
Axiom proof_of_count_decompositions_safety_wit_42 : count_decompositions_safety_wit_42.
Axiom proof_of_count_decompositions_safety_wit_43 : count_decompositions_safety_wit_43.
Axiom proof_of_count_decompositions_safety_wit_44 : count_decompositions_safety_wit_44.
Axiom proof_of_count_decompositions_safety_wit_45 : count_decompositions_safety_wit_45.
Axiom proof_of_count_decompositions_safety_wit_46 : count_decompositions_safety_wit_46.
Axiom proof_of_count_decompositions_safety_wit_47 : count_decompositions_safety_wit_47.
Axiom proof_of_count_decompositions_safety_wit_48 : count_decompositions_safety_wit_48.
Axiom proof_of_count_decompositions_safety_wit_49 : count_decompositions_safety_wit_49.
Axiom proof_of_count_decompositions_safety_wit_50 : count_decompositions_safety_wit_50.
Axiom proof_of_count_decompositions_safety_wit_51 : count_decompositions_safety_wit_51.
Axiom proof_of_count_decompositions_safety_wit_52 : count_decompositions_safety_wit_52.
Axiom proof_of_count_decompositions_safety_wit_53 : count_decompositions_safety_wit_53.
Axiom proof_of_count_decompositions_safety_wit_54 : count_decompositions_safety_wit_54.
Axiom proof_of_count_decompositions_safety_wit_55 : count_decompositions_safety_wit_55.
Axiom proof_of_count_decompositions_safety_wit_56 : count_decompositions_safety_wit_56.
Axiom proof_of_count_decompositions_entail_wit_1 : count_decompositions_entail_wit_1.
Axiom proof_of_count_decompositions_entail_wit_2 : count_decompositions_entail_wit_2.
Axiom proof_of_count_decompositions_entail_wit_3 : count_decompositions_entail_wit_3.
Axiom proof_of_count_decompositions_entail_wit_4_1 : count_decompositions_entail_wit_4_1.
Axiom proof_of_count_decompositions_entail_wit_4_2 : count_decompositions_entail_wit_4_2.
Axiom proof_of_count_decompositions_entail_wit_5 : count_decompositions_entail_wit_5.
Axiom proof_of_count_decompositions_entail_wit_6 : count_decompositions_entail_wit_6.
Axiom proof_of_count_decompositions_entail_wit_7 : count_decompositions_entail_wit_7.
Axiom proof_of_count_decompositions_entail_wit_8 : count_decompositions_entail_wit_8.
Axiom proof_of_count_decompositions_entail_wit_9 : count_decompositions_entail_wit_9.
Axiom proof_of_count_decompositions_entail_wit_10_1 : count_decompositions_entail_wit_10_1.
Axiom proof_of_count_decompositions_entail_wit_10_2 : count_decompositions_entail_wit_10_2.
Axiom proof_of_count_decompositions_entail_wit_11 : count_decompositions_entail_wit_11.
Axiom proof_of_count_decompositions_entail_wit_12 : count_decompositions_entail_wit_12.
Axiom proof_of_count_decompositions_entail_wit_13 : count_decompositions_entail_wit_13.
Axiom proof_of_count_decompositions_entail_wit_14_1 : count_decompositions_entail_wit_14_1.
Axiom proof_of_count_decompositions_entail_wit_14_2 : count_decompositions_entail_wit_14_2.
Axiom proof_of_count_decompositions_return_wit_1 : count_decompositions_return_wit_1.
Axiom proof_of_count_decompositions_partial_solve_wit_1 : count_decompositions_partial_solve_wit_1.
Axiom proof_of_count_decompositions_partial_solve_wit_2 : count_decompositions_partial_solve_wit_2.
Axiom proof_of_count_decompositions_partial_solve_wit_3 : count_decompositions_partial_solve_wit_3.
Axiom proof_of_count_decompositions_partial_solve_wit_4 : count_decompositions_partial_solve_wit_4.
Axiom proof_of_count_decompositions_partial_solve_wit_5 : count_decompositions_partial_solve_wit_5.
Axiom proof_of_count_decompositions_partial_solve_wit_6 : count_decompositions_partial_solve_wit_6.
Axiom proof_of_count_decompositions_partial_solve_wit_7 : count_decompositions_partial_solve_wit_7.
Axiom proof_of_count_decompositions_partial_solve_wit_8 : count_decompositions_partial_solve_wit_8.
Axiom proof_of_count_decompositions_partial_solve_wit_9 : count_decompositions_partial_solve_wit_9.
Axiom proof_of_count_decompositions_partial_solve_wit_10 : count_decompositions_partial_solve_wit_10.
Axiom proof_of_count_decompositions_partial_solve_wit_11 : count_decompositions_partial_solve_wit_11.
Axiom proof_of_count_decompositions_partial_solve_wit_12 : count_decompositions_partial_solve_wit_12.
Axiom proof_of_count_decompositions_partial_solve_wit_13 : count_decompositions_partial_solve_wit_13.
Axiom proof_of_count_decompositions_partial_solve_wit_14 : count_decompositions_partial_solve_wit_14.
Axiom proof_of_count_decompositions_partial_solve_wit_15 : count_decompositions_partial_solve_wit_15.
Axiom proof_of_count_decompositions_partial_solve_wit_16 : count_decompositions_partial_solve_wit_16.
Axiom proof_of_count_decompositions_partial_solve_wit_17 : count_decompositions_partial_solve_wit_17.
Axiom proof_of_count_decompositions_partial_solve_wit_18 : count_decompositions_partial_solve_wit_18.
Axiom proof_of_count_decompositions_partial_solve_wit_19 : count_decompositions_partial_solve_wit_19.
Axiom proof_of_count_decompositions_partial_solve_wit_20 : count_decompositions_partial_solve_wit_20.

End VC_Correct.
