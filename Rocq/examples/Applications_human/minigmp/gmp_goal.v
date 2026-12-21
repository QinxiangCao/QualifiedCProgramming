From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_c_program.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_c_program_spec.
Import gmp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Local Open Scope sac_scope.

(*----- Function gmp_abs -----*)

Definition gmp_abs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gmp_abs_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition gmp_abs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
).

Definition gmp_abs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  (x = (Zabs (x)))
.

Definition gmp_abs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
).

Definition gmp_abs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((-x) = (Zabs (x)))
.

(*----- Function gmp_max -----*)

Definition gmp_max_return_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  TT && emp 
|--
  “ (a = (Z.max (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  TT && emp 
|--
  “ (a = (Z.max (a) (b))) ”
  &&  emp
).

Definition gmp_max_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  (a = (Z.max (a) (b)))
.

Definition gmp_max_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  TT && emp 
|--
  “ (b = (Z.max (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  TT && emp 
|--
  “ (b = (Z.max (a) (b))) ”
  &&  emp
).

Definition gmp_max_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  (b = (Z.max (a) (b)))
.

(*----- Function gmp_cmp -----*)

Definition gmp_cmp_safety_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition gmp_cmp_safety_wit_2 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition gmp_cmp_safety_wit_3 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition gmp_cmp_safety_wit_4 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a > b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ False ”
.

Definition gmp_cmp_return_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  TT && emp 
|--
  “ (a = b) ”
  &&  “ ((0 - 0 ) = 0) ”
  &&  emp
.

Definition gmp_cmp_return_wit_2 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  TT && emp 
|--
  “ (a < b) ”
  &&  “ ((0 - 1 ) = (-1)) ”
  &&  emp
.

Definition gmp_cmp_return_wit_3 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  TT && emp 
|--
  “ (a > b) ”
  &&  “ ((1 - 0 ) = 1) ”
  &&  emp
.

(*----- Function mpn_copyi -----*)

Definition mpn_copyi_safety_wit_1 :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (UIntArray.full s n l )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (UIntArray.undef_full d n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_copyi_safety_wit_2 :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_copyi_safety_wit_3 :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_copyi_entail_wit_1 :=
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  (UIntArray.full s n l )
  **  (UIntArray.undef_full d n )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full d 0 ((@sublist Z) (0) (0) (l)) )
  **  (UIntArray.undef_seg d 0 n )
  **  (UIntArray.full s n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (0 <= n) ”
  &&  “ (((@sublist Z) (0) (0) (l)) = (@nil Z)) ”
  &&  emp
).

Definition mpn_copyi_entail_wit_1_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  (0 <= n)
.

Definition mpn_copyi_entail_wit_1_split_goal_2 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )),
  (((@sublist Z) (0) (0) (l)) = (@nil Z))
.

Definition mpn_copyi_entail_wit_2 :=
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full d (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l)) )
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l))) ”
  &&  emp
).

Definition mpn_copyi_entail_wit_2_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (((@app Z) (((@sublist Z) (0) (i) (l))) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (l)))
.

Definition mpn_copyi_return_wit_1 :=
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
  **  (UIntArray.full s n l )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )
) \/
(
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.full s n l )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )
).

Definition mpn_copyi_return_wit_1_split_goal_spatial :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.full s n l )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )
.

Definition mpn_copyi_partial_solve_wit_1 :=
forall (val: Z) (d: Z) (s: Z) (n: Z) ,
  (mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )
|--
  (mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )
.

Definition mpn_copyi_partial_solve_wit_2 :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
  **  (UIntArray.full s n l )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((s + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i s i 0 n l )
  **  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
.

Definition mpn_copyi_partial_solve_wit_3 :=
forall (val: Z) (d: Z) (s: Z) (n: Z) (l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full s n l )
  **  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
  **  (UIntArray.undef_seg d i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((d + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg d (i + 1 ) n )
  **  (UIntArray.full s n l )
  **  (UIntArray.full d i ((@sublist Z) (0) (i) (l)) )
.

Definition mpn_copyi_which_implies_wit_1 :=
(
forall (val: Z) (n: Z) (s: Z) ,
  (mpd_store_Z UINT_MOD s val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full s n l )
) \/
(
forall (val: Z) (n: Z) (s: Z) ,
  (mpd_store_Z UINT_MOD s val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full s n l )
).

(*----- Function mpn_cmp -----*)

Definition mpn_cmp_safety_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l1 )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l2 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_cmp_safety_wit_2 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l1 )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_3 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((-1) <= n_2)) (PreH2 : (n_2 < n)) (PreH3 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH4 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH5 : ((last (l1) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l1 )) (PreH7 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH8 : ((last (l2) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l2 )) (PreH10 : (n = ((@Zlength Z) (l1)))) (PreH11 : (n = ((@Zlength Z) (l2)))) (PreH12 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l1 )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_cmp_safety_wit_4 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_5 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition mpn_cmp_safety_wit_6 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_7 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )) (PreH12 : (n = ((@Zlength Z) (l1)))) (PreH13 : (n = ((@Zlength Z) (l2)))) (PreH14 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_cmp_safety_wit_8 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )) (PreH12 : (n = ((@Zlength Z) (l1)))) (PreH13 : (n = ((@Zlength Z) (l2)))) (PreH14 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_9 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )) (PreH11 : (n = ((@Zlength Z) (l1)))) (PreH12 : (n = ((@Zlength Z) (l2)))) (PreH13 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l1 )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_cmp_entail_wit_1 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@sublist Z) (((n - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= n) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
) \/
(
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  TT && emp 
|--
  “ (((@sublist Z) (((n - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (l2))) ”
  &&  emp
).

Definition mpn_cmp_entail_wit_1_split_goal_1 :=
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  (((@sublist Z) (((n - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (l2)))
.

Definition mpn_cmp_entail_wit_2 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )) (PreH12 : (n = ((@Zlength Z) (l1)))) (PreH13 : (n = ((@Zlength Z) (l2)))) (PreH14 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ ((-1) <= (n_2 - 1 )) ”
  &&  “ ((n_2 - 1 ) < n) ”
  &&  “ (((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= n) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
) \/
(
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )) (PreH12 : (n = ((@Zlength Z) (l1)))) (PreH13 : (n = ((@Zlength Z) (l2)))) (PreH14 : (0 <= n)),
  TT && emp 
|--
  “ (((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l2))) ”
  &&  emp
).

Definition mpn_cmp_entail_wit_2_split_goal_1 :=
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )) (PreH12 : (n = ((@Zlength Z) (l1)))) (PreH13 : (n = ((@Zlength Z) (l2)))) (PreH14 : (0 <= n)),
  (((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l2)))
.

Definition mpn_cmp_return_wit_1 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )) (PreH11 : (n = ((@Zlength Z) (l1)))) (PreH12 : (n = ((@Zlength Z) (l2)))) (PreH13 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (val1 = val2) ”
  &&  “ (0 = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )) (PreH11 : (n = ((@Zlength Z) (l1)))) (PreH12 : (n = ((@Zlength Z) (l2)))) (PreH13 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (val1 = val2) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
).

Definition mpn_cmp_return_wit_1_split_goal_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )) (PreH11 : (n = ((@Zlength Z) (l1)))) (PreH12 : (n = ((@Zlength Z) (l2)))) (PreH13 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (val1 = val2) ”
.

Definition mpn_cmp_return_wit_1_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )) (PreH11 : (n = ((@Zlength Z) (l1)))) (PreH12 : (n = ((@Zlength Z) (l2)))) (PreH13 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_return_wit_2 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 > val2) ”
  &&  “ (1 = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 > val2) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
).

Definition mpn_cmp_return_wit_2_split_goal_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 > val2) ”
.

Definition mpn_cmp_return_wit_2_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_return_wit_3 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 < val2) ”
  &&  “ ((-1) = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 < val2) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
).

Definition mpn_cmp_return_wit_3_split_goal_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 < val2) ”
.

Definition mpn_cmp_return_wit_3_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )) (PreH13 : (n = ((@Zlength Z) (l1)))) (PreH14 : (n = ((@Zlength Z) (l2)))) (PreH15 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_partial_solve_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z)  (PreH1 : (0 <= n)),
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
|--
  “ (0 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_partial_solve_wit_2 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )) (PreH11 : (n = ((@Zlength Z) (l1)))) (PreH12 : (n = ((@Zlength Z) (l2)))) (PreH13 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= n) ”
  &&  (((ap + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l1 0))
  **  (UIntArray.missing_i ap n_2 0 n l1 )
  **  (UIntArray.full bp n l2 )
.

Definition mpn_cmp_partial_solve_wit_3 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )) (PreH11 : (n = ((@Zlength Z) (l1)))) (PreH12 : (n = ((@Zlength Z) (l2)))) (PreH13 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= n) ”
  &&  (((bp + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l2 0))
  **  (UIntArray.missing_i bp n_2 0 n l2 )
  **  (UIntArray.full ap n l1 )
.

Definition mpn_cmp_partial_solve_wit_4 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )) (PreH12 : (n = ((@Zlength Z) (l1)))) (PreH13 : (n = ((@Zlength Z) (l2)))) (PreH14 : (0 <= n)),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ ((Znth n_2 l1 0) <> (Znth n_2 l2 0)) ”
  &&  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= n) ”
  &&  (((ap + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l1 0))
  **  (UIntArray.missing_i ap n_2 0 n l1 )
  **  (UIntArray.full bp n l2 )
.

Definition mpn_cmp_partial_solve_wit_5 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )) (PreH12 : (n = ((@Zlength Z) (l1)))) (PreH13 : (n = ((@Zlength Z) (l2)))) (PreH14 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ ((Znth n_2 l1 0) <> (Znth n_2 l2 0)) ”
  &&  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= n) ”
  &&  (((bp + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l2 0))
  **  (UIntArray.missing_i bp n_2 0 n l2 )
  **  (UIntArray.full ap n l1 )
.

Definition mpn_cmp_which_implies_wit_1 :=
(
forall (val1: Z) (val2: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
) \/
(
forall (val1: Z) (val2: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
).

(*----- Function mpn_cmp4 -----*)

Definition mpn_cmp4_safety_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition mpn_cmp4_safety_wit_2 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp4_safety_wit_3 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp4_return_wit_1 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 < val2)) (PreH2 : (retval = (-1))) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  “ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 < val2)) (PreH2 : (retval = (-1))) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
).

Definition mpn_cmp4_return_wit_1_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 < val2)) (PreH2 : (retval = (-1))) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
.

Definition mpn_cmp4_return_wit_2 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 = val2)) (PreH2 : (retval = 0)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  “ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 = val2)) (PreH2 : (retval = 0)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
).

Definition mpn_cmp4_return_wit_2_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 = val2)) (PreH2 : (retval = 0)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
.

Definition mpn_cmp4_return_wit_3 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 > val2)) (PreH2 : (retval = 1)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  “ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 > val2)) (PreH2 : (retval = 1)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
).

Definition mpn_cmp4_return_wit_3_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 > val2)) (PreH2 : (retval = 1)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
.

Definition mpn_cmp4_return_wit_4 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (val1 < val2) ”
  &&  “ ((-1) = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  TT && emp 
|--
  “ (val1 < val2) ”
  &&  emp
).

Definition mpn_cmp4_return_wit_4_split_goal_1 :=
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (val1 < val2)
.

Definition mpn_cmp4_return_wit_5 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (val1 > val2) ”
  &&  “ (1 = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  TT && emp 
|--
  “ (val1 > val2) ”
  &&  emp
).

Definition mpn_cmp4_return_wit_5_split_goal_1 :=
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (val1 > val2)
.

Definition mpn_cmp4_partial_solve_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an = bn)) (PreH2 : (an >= 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (0 <= an) ”
  &&  “ (an = bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
.

(*----- Function mpn_normalized_size -----*)

Definition mpn_normalized_size_safety_wit_1 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : (n_2 <= n)) (PreH3 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_normalized_size_safety_wit_2 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_normalized_size_safety_wit_3 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_normalized_size_safety_wit_4 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_normalized_size_safety_wit_5 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_normalized_size_safety_wit_6 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.undef_seg xp n_2 n )
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_normalized_size_entail_wit_1 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH2 : (list_within_bound UINT_MOD l )) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  (UIntArray.full xp n l )
|--
  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= n) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "xp" ) )) # Ptr  |-> xp)
  **  (UIntArray.full xp n l )
.

Definition mpn_normalized_size_entail_wit_2 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= n)),
  (UIntArray.full xp n l )
|--
  “ (n >= 0) ”
  &&  “ (n <= n) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (l)))) = val) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= n) ”
  &&  (UIntArray.full xp n ((@sublist Z) (0) (n) (l)) )
  **  (UIntArray.undef_seg xp n n )
) \/
(
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= n)),
  TT && emp 
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (l)))) = val) ”
  &&  “ (l = ((@sublist Z) (0) (n) (l))) ”
  &&  emp
).

Definition mpn_normalized_size_entail_wit_2_split_goal_1 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= n)),
  ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n) (l)))) = val)
.

Definition mpn_normalized_size_entail_wit_2_split_goal_2 :=
forall (val: Z) (n: Z) (l: (@list Z))  (PreH1 : (n <= INT_MAX)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (0 <= n)),
  (l = ((@sublist Z) (0) (n) (l)))
.

Definition mpn_normalized_size_entail_wit_3 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ ((n_2 - 1 ) >= 0) ”
  &&  “ ((n_2 - 1 ) <= n) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (l)))) = val) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= n) ”
  &&  (UIntArray.full xp (n_2 - 1 ) ((@sublist Z) (0) ((n_2 - 1 )) (l)) )
  **  (UIntArray.undef_seg xp (n_2 - 1 ) n )
) \/
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (l)))) = val) ”
  &&  (UIntArray.full xp (n_2 - 1 ) ((@sublist Z) (0) ((n_2 - 1 )) (l)) )
  **  (UIntArray.undef_seg xp (n_2 - 1 ) n )
).

Definition mpn_normalized_size_entail_wit_3_split_goal_1 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((n_2 - 1 )) (l)))) = val) ”
.

Definition mpn_normalized_size_entail_wit_3_split_goal_spatial :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) = 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  (UIntArray.full xp (n_2 - 1 ) ((@sublist Z) (0) ((n_2 - 1 )) (l)) )
  **  (UIntArray.undef_seg xp (n_2 - 1 ) n )
.

Definition mpn_normalized_size_return_wit_1 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ (0 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD xp val n_2 )
  **  (UIntArray.undef_seg xp n_2 n )
) \/
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
).

Definition mpn_normalized_size_return_wit_1_split_goal_spatial :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 <= 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
.

Definition mpn_normalized_size_return_wit_2 :=
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ (0 <= n_2) ”
  &&  “ (n_2 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD xp val n_2 )
  **  (UIntArray.undef_seg xp n_2 n )
) \/
(
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
).

Definition mpn_normalized_size_return_wit_2_split_goal_spatial :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : ((Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0) <> 0)) (PreH2 : (n_2 > 0)) (PreH3 : (n_2 >= 0)) (PreH4 : (n_2 <= n)) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
|--
  (mpd_store_Z_compact UINT_MOD xp val n_2 )
.

Definition mpn_normalized_size_partial_solve_wit_1 :=
forall (val: Z) (xp: Z) (n: Z)  (PreH1 : (0 <= n)),
  (mpd_store_Z UINT_MOD xp val n )
|--
  “ (0 <= n) ”
  &&  (mpd_store_Z UINT_MOD xp val n )
.

Definition mpn_normalized_size_partial_solve_wit_2 :=
forall (val: Z) (xp: Z) (n: Z) (l: (@list Z)) (n_2: Z)  (PreH1 : (n_2 > 0)) (PreH2 : (n_2 >= 0)) (PreH3 : (n_2 <= n)) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (0 <= n)),
  (UIntArray.full xp n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
|--
  “ (n_2 > 0) ”
  &&  “ (n_2 >= 0) ”
  &&  “ (n_2 <= n) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (n_2) (l)))) = val) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= n) ”
  &&  (((xp + ((n_2 - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth (n_2 - 1 ) ((@sublist Z) (0) (n_2) (l)) 0))
  **  (UIntArray.missing_i xp (n_2 - 1 ) 0 n_2 ((@sublist Z) (0) (n_2) (l)) )
  **  (UIntArray.undef_seg xp n_2 n )
.

Definition mpn_normalized_size_which_implies_wit_1 :=
(
forall (val: Z) (n: Z) (xp: Z) ,
  (mpd_store_Z UINT_MOD xp val n )
|--
  EX (l: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (UIntArray.full xp n l )
) \/
(
forall (val: Z) (n: Z) (xp: Z) ,
  (mpd_store_Z UINT_MOD xp val n )
|--
  EX (l: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (UIntArray.full xp n l )
).

(*----- Function mpn_add_1 -----*)

Definition mpn_add_1_safety_wit_1 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (n > 0)) (PreH5 : (0 <= b)) (PreH6 : (b <= UINT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> b)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_1_safety_wit_2 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 0)
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition mpn_add_1_safety_wit_3 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_1_safety_wit_4 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 1)
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition mpn_add_1_safety_wit_5 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_1_safety_wit_6 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_1_safety_wit_7 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_1_safety_wit_8 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_1_safety_wit_9 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_1_entail_wit_1_1 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
|--
  EX (l'_2: (@list Z))  (val1_2: Z)  (val2_2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < UINT_MOD) ”
  &&  “ ((val2_2 + (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1_2 + b )) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l'_2)) = val2_2) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.full rp (i + 1 ) l'_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) + (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) + b )) ”
  &&  emp
).

Definition mpn_add_1_entail_wit_1_1_split_goal_1 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
.

Definition mpn_add_1_entail_wit_1_1_split_goal_2 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (((@Zlength Z) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_1_entail_wit_1_1_split_goal_3 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) + (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) + b ))
.

Definition mpn_add_1_entail_wit_1_2 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
|--
  EX (l'_2: (@list Z))  (val1_2: Z)  (val2_2: Z) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < UINT_MOD) ”
  &&  “ ((val2_2 + (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val1_2 + b )) ”
  &&  “ (((@Zlength Z) (l'_2)) = (i + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) = val1_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l'_2)) = val2_2) ”
  &&  “ (list_within_bound UINT_MOD l'_2 ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.full rp (i + 1 ) l'_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) + (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) + b )) ”
  &&  “ (1 < UINT_MOD) ”
  &&  emp
).

Definition mpn_add_1_entail_wit_1_2_split_goal_1 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (list_within_bound UINT_MOD ((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))) )
.

Definition mpn_add_1_entail_wit_1_2_split_goal_2 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (((@Zlength Z) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_1_entail_wit_1_2_split_goal_3 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (((list_to_Z (UINT_MOD) (((@app Z) (l') (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32))) ((@nil Z))))))) + (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) + b ))
.

Definition mpn_add_1_entail_wit_1_2_split_goal_4 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (1 < UINT_MOD)
.

Definition mpn_add_1_entail_wit_2_1 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
|--
  EX (l': (@list Z))  (val1: Z)  (val2: Z) ,
  “ (1 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < UINT_MOD) ”
  &&  “ ((val2 + (0 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = (val1 + b )) ”
  &&  “ (((@Zlength Z) (l')) = (0 + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.full rp (0 + 1 ) l' )
  **  (UIntArray.undef_seg rp (0 + 1 ) n )
) \/
(
forall (val: Z) (rp: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= 0)) (PreH3 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= b)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (n > 0)) (PreH8 : (0 <= b)) (PreH9 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
|--
  EX (l': (@list Z)) ,
  “ (1 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < UINT_MOD) ”
  &&  “ (((list_to_Z (UINT_MOD) (l')) + (0 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) + b )) ”
  &&  “ (((@Zlength Z) (l')) = (0 + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full rp (0 + 1 ) l' )
).

Definition mpn_add_1_entail_wit_2_2 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
|--
  EX (l': (@list Z))  (val1: Z)  (val2: Z) ,
  “ (1 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < UINT_MOD) ”
  &&  “ ((val2 + (1 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = (val1 + b )) ”
  &&  “ (((@Zlength Z) (l')) = (0 + 1 )) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.full rp (0 + 1 ) l' )
  **  (UIntArray.undef_seg rp (0 + 1 ) n )
) \/
(
forall (val: Z) (rp: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= 0)) (PreH3 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) < b)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (n > 0)) (PreH8 : (0 <= b)) (PreH9 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) + b )) (32)))
|--
  EX (l': (@list Z)) ,
  “ (1 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < UINT_MOD) ”
  &&  “ (((list_to_Z (UINT_MOD) (l')) + (1 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) + b )) ”
  &&  “ (((@Zlength Z) (l')) = (0 + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full rp (0 + 1 ) l' )
).

Definition mpn_add_1_return_wit_1 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 < UINT_MOD)) (PreH6 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH7 : (((@Zlength Z) (l')) = i)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH9 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH10 : (list_within_bound UINT_MOD l' )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH13 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.full rp i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  EX (val': Z) ,
  “ ((val' + (b_2 * (Z.pow (UINT_MOD) (n)) ) ) = (val + b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )
) \/
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 < UINT_MOD)) (PreH6 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH7 : (((@Zlength Z) (l')) = i)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH9 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH10 : (list_within_bound UINT_MOD l' )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH13 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.full rp i l' )
|--
  EX (val': Z) ,
  “ ((val' + (b_2 * (Z.pow (UINT_MOD) (n)) ) ) = (val + b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )
).

Definition mpn_add_1_partial_solve_wit_1 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= b)) (PreH3 : (b <= UINT_MAX)),
  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )
|--
  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_add_1_partial_solve_wit_2 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (n > 0)) (PreH5 : (0 <= b)) (PreH6 : (b <= UINT_MAX)),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (((ap + (0 * sizeof(UINT)))) # UInt  |-> (Znth 0 l 0))
  **  (UIntArray.missing_i ap 0 0 n l )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_add_1_partial_solve_wit_3 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) >= b) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (((rp + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
.

Definition mpn_add_1_partial_solve_wit_4 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ ((unsigned_last_nbits (((Znth 0 l 0) + b )) (32)) < b) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (((rp + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
.

Definition mpn_add_1_partial_solve_wit_5 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.full rp i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) >= b_2) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 < UINT_MOD) ”
  &&  “ ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b )) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  (UIntArray.full rp i l' )
.

Definition mpn_add_1_partial_solve_wit_6 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2)) (PreH2 : (i < n)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < UINT_MOD)) (PreH7 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH8 : (((@Zlength Z) (l')) = i)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH10 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH11 : (list_within_bound UINT_MOD l' )) (PreH12 : (((@Zlength Z) (l)) = n)) (PreH13 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.full rp i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((Znth i l 0) + b_2 )) (32)) < b_2) ”
  &&  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 < UINT_MOD) ”
  &&  “ ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b )) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  (UIntArray.full rp i l' )
.

Definition mpn_add_1_partial_solve_wit_7 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (l': (@list Z)) (val1: Z) (val2: Z) (i: Z) (b_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 < UINT_MOD)) (PreH6 : ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b ))) (PreH7 : (((@Zlength Z) (l')) = i)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1)) (PreH9 : ((list_to_Z (UINT_MOD) (l')) = val2)) (PreH10 : (list_within_bound UINT_MOD l' )) (PreH11 : (((@Zlength Z) (l)) = n)) (PreH12 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH13 : (list_within_bound UINT_MOD l )),
  (UIntArray.full ap n l )
  **  (UIntArray.full rp i l' )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 < UINT_MOD) ”
  &&  “ ((val2 + (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = (val1 + b )) ”
  &&  “ (((@Zlength Z) (l')) = i) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) = val1) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val2) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i ap i 0 n l )
  **  (UIntArray.full rp i l' )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_add_1_which_implies_wit_1 :=
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
) \/
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
).

(*----- Function mpn_add_n -----*)

Definition mpn_add_n_safety_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_add_n_safety_wit_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_4 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_5 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_6 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_7 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_8 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_safety_wit_9 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_add_n_safety_wit_10 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "r" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)))
  **  ((( &( "b" ) )) # UInt  |-> (Znth i l_b 0))
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l_a 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_add_n_entail_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.undef_full rp n )
|--
  EX (l_r: (@list Z))  (val_a_prefix: Z)  (val_b_prefix: Z)  (val_r: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = 0) ”
  &&  “ ((val_r + (0 * (Z.pow (UINT_MOD) (0)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp 0 l_r )
  **  (UIntArray.undef_seg rp 0 n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_1_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_1_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition mpn_add_n_entail_wit_1_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_add_n_entail_wit_2_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 0 )) ”
  &&  “ ((0 + 0 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_2_1_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_2_1_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_2_1_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_entail_wit_2_2 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_2_2_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_2_2_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_2_2_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_entail_wit_2_3 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 0 )) ”
  &&  “ ((1 + 0 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_2_3_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_2_3_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_2_3_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_entail_wit_2_4 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full rp (i + 1 ) ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (l_r_2: (@list Z))  (val_a_prefix_2: Z)  (val_b_prefix_2: Z)  (val_r_2: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 1 )) ”
  &&  “ ((1 + 1 ) <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) = val_a_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) = val_b_prefix_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r_2)) = val_r_2) ”
  &&  “ (list_within_bound UINT_MOD l_r_2 ) ”
  &&  “ (((@Zlength Z) (l_r_2)) = (i + 1 )) ”
  &&  “ ((val_r_2 + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = (val_a_prefix_2 + val_b_prefix_2 )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (UIntArray.full rp (i + 1 ) l_r_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_add_n_entail_wit_2_4_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) + ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_add_n_entail_wit_2_4_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (((@Zlength Z) (((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_add_n_entail_wit_2_4_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (list_within_bound UINT_MOD ((@app Z) (l_r) (((@cons Z) ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32))) ((@nil Z))))) )
.

Definition mpn_add_n_return_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full rp i l_r )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out + (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )
).

Definition mpn_add_n_partial_solve_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z)  (PreH1 : (n >= 0)),
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )
|--
  “ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_add_n_partial_solve_wit_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_a 0))
  **  (UIntArray.missing_i ap i 0 n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full bp n l_b )
.

Definition mpn_add_n_partial_solve_wit_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= UINT_MAX)) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH7 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH8 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH9 : (list_within_bound UINT_MOD l_r )) (PreH10 : (((@Zlength Z) (l_r)) = i)) (PreH11 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH12 : (((@Zlength Z) (l_a)) = n)) (PreH13 : (((@Zlength Z) (l_b)) = n)) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : (list_within_bound UINT_MOD l_a )) (PreH16 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH17 : (list_within_bound UINT_MOD l_b )) (PreH18 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
  **  (UIntArray.full bp n l_b )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((bp + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_b 0))
  **  (UIntArray.missing_i bp i 0 n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_add_n_partial_solve_wit_4 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_partial_solve_wit_5 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_partial_solve_wit_6 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) >= (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_partial_solve_wit_7 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (l_r: (@list Z)) (val_a_prefix: Z) (val_b_prefix: Z) (val_r: Z) (i: Z) (cy: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0))) (PreH2 : ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix)) (PreH9 : ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : (((@Zlength Z) (l_r)) = i)) (PreH13 : ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix ))) (PreH14 : (((@Zlength Z) (l_a)) = n)) (PreH15 : (((@Zlength Z) (l_b)) = n)) (PreH16 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH17 : (list_within_bound UINT_MOD l_a )) (PreH18 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH19 : (list_within_bound UINT_MOD l_b )) (PreH20 : (n >= 0)),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) + (Znth i l_b 0) )) (32)) < (Znth i l_b 0)) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_a 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) = val_a_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) = val_b_prefix) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ (((@Zlength Z) (l_r)) = i) ”
  &&  “ ((val_r + (cy * (Z.pow (UINT_MOD) (i)) ) ) = (val_a_prefix + val_b_prefix )) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (n >= 0) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.full rp i l_r )
.

Definition mpn_add_n_which_implies_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
).

(*----- Function mpn_add -----*)

Definition mpn_add_safety_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z) (l_r: (@list Z))  (PreH1 : (an > bn)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (an >= INT_MIN)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (((@Zlength Z) (l_r)) = bn)) (PreH9 : ((list_to_Z (UINT_MOD) (l_r)) = val_r_out)) (PreH10 : (list_within_bound UINT_MOD l_r )) (PreH11 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH12 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH13 : (an >= bn)) (PreH14 : (an >= 0)) (PreH15 : (bn >= 0)),
  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ ((an - bn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (an - bn )) ”
.

Definition mpn_add_entail_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z) (l_r: (@list Z))  (PreH1 : (((@Zlength Z) (l_r)) = bn)) (PreH2 : ((list_to_Z (UINT_MOD) (l_r)) = val_r_out)) (PreH3 : (list_within_bound UINT_MOD l_r )) (PreH4 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH5 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH6 : (an >= bn)) (PreH7 : (an >= 0)) (PreH8 : (bn >= 0)),
  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r_out) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
.

Definition mpn_add_return_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z) (l_r: (@list Z)) (retval_2: Z) (val': Z)  (PreH1 : ((val' + (retval_2 * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high + retval ))) (PreH2 : (an > bn)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= UINT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : (an >= INT_MIN)) (PreH8 : (bn >= INT_MIN)) (PreH9 : (((@Zlength Z) (l_r)) = bn)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r_out)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH13 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH14 : (an >= bn)) (PreH15 : (an >= 0)) (PreH16 : (bn >= 0)),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 + (retval_2 * (Z.pow (UINT_MOD) (an)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out_2 an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z) (l_r: (@list Z)) (retval_2: Z) (val': Z)  (PreH1 : ((val' + (retval_2 * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high + retval ))) (PreH2 : (an > bn)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= UINT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : (an >= INT_MIN)) (PreH8 : (bn >= INT_MIN)) (PreH9 : (((@Zlength Z) (l_r)) = bn)) (PreH10 : ((list_to_Z (UINT_MOD) (l_r)) = val_r_out)) (PreH11 : (list_within_bound UINT_MOD l_r )) (PreH12 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH13 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH14 : (an >= bn)) (PreH15 : (an >= 0)) (PreH16 : (bn >= 0)),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 + (retval_2 * (Z.pow (UINT_MOD) (an)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out_2 an )
).

Definition mpn_add_return_wit_2 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z) (l_r: (@list Z))  (PreH1 : (an <= bn)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (an >= INT_MIN)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (((@Zlength Z) (l_r)) = bn)) (PreH9 : ((list_to_Z (UINT_MOD) (l_r)) = val_r_out)) (PreH10 : (list_within_bound UINT_MOD l_r )) (PreH11 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH12 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH13 : (an >= bn)) (PreH14 : (an >= 0)) (PreH15 : (bn >= 0)),
  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 + (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out_2 an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z) (l_r: (@list Z))  (PreH1 : (an <= bn)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (an >= INT_MIN)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (((@Zlength Z) (l_r)) = bn)) (PreH9 : ((list_to_Z (UINT_MOD) (l_r)) = val_r_out)) (PreH10 : (list_within_bound UINT_MOD l_r )) (PreH11 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH12 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH13 : (an >= bn)) (PreH14 : (an >= 0)) (PreH15 : (bn >= 0)),
  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 + (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out_2 an )
).

Definition mpn_add_partial_solve_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an >= 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
|--
  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
.

Definition mpn_add_partial_solve_wit_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z)  (PreH1 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (an >= bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
|--
  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (UIntArray.undef_full rp an )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_add_partial_solve_wit_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z)  (PreH1 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (an >= bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  “ (bn >= 0) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
.

Definition mpn_add_partial_solve_wit_4 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH2 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH3 : (an >= bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
.

Definition mpn_add_partial_solve_wit_5 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r_out: Z) (l_r: (@list Z))  (PreH1 : (an > bn)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (an >= INT_MIN)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (((@Zlength Z) (l_r)) = bn)) (PreH9 : ((list_to_Z (UINT_MOD) (l_r)) = val_r_out)) (PreH10 : (list_within_bound UINT_MOD l_r )) (PreH11 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b ))) (PreH12 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH13 : (an >= bn)) (PreH14 : (an >= 0)) (PreH15 : (bn >= 0)),
  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  “ ((an - bn ) > 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an > bn) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r_out) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low + val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_add_which_implies_wit_1 :=
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
) \/
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
).

Definition mpn_add_which_implies_wit_2 :=
(
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
) \/
(
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
).

Definition mpn_add_which_implies_wit_2_split_goal_spatial :=
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
.

Definition mpn_add_which_implies_wit_3 :=
(
forall (val_r_out: Z) (bn: Z) (rp: Z) ,
  (mpd_store_Z UINT_MOD rp val_r_out bn )
|--
  EX (l_r: (@list Z)) ,
  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r_out) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  (UIntArray.full rp bn l_r )
) \/
(
forall (val_r_out: Z) (bn: Z) (rp: Z) ,
  (mpd_store_Z UINT_MOD rp val_r_out bn )
|--
  EX (l_r: (@list Z)) ,
  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r_out) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  (UIntArray.full rp bn l_r )
).

(*----- Function gmp_umul_ppmm -----*)

Definition gmp_umul_ppmm_safety_wit_1 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_safety_wit_2 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_3 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_4 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_safety_wit_5 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_6 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_7 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_8 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_9 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (65536 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65536) ”
.

Definition gmp_umul_ppmm_safety_wit_10 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_11 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_12 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_13 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_14 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_15 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_16 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_safety_wit_17 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_18 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_19 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_entail_wit_1 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z) ,
  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (u >= 0) ”
  &&  “ (v >= 0) ”
  &&  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((( &( "v" ) )) # UInt  |-> v)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
.

Definition gmp_umul_ppmm_entail_wit_2 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= u)) (PreH2 : (u <= UINT_MAX)) (PreH3 : (u <= UINT_MAX)) (PreH4 : (v <= UINT_MAX)) (PreH5 : (u >= 0)) (PreH6 : (v >= 0)),
  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((( &( "v" ) )) # UInt  |-> v)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (u >= 0) ”
  &&  “ (v >= 0) ”
  &&  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
.

Definition gmp_umul_ppmm_return_wit_1 :=
(
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((w0) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)))
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)
) \/
(
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  TT && emp 
|--
  “ ((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v )) ”
  &&  emp
).

Definition gmp_umul_ppmm_return_wit_1_split_goal_1 :=
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v ))
.

Definition gmp_umul_ppmm_return_wit_2 :=
(
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((w0) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)))
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)
) \/
(
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  TT && emp 
|--
  “ ((((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v )) ”
  &&  emp
).

Definition gmp_umul_ppmm_return_wit_2_split_goal_1 :=
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v ))
.

(*----- Function mpn_mul_1 -----*)

Definition mpn_mul_1_safety_wit_1 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "cl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_mul_1_safety_wit_2 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "cl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_mul_1_safety_wit_3 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (0 + hpl ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_mul_1_safety_wit_4 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (0 + hpl ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_mul_1_safety_wit_5 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits ((1 + hpl )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_mul_1_safety_wit_6 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits ((1 + hpl )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_mul_1_entail_wit_1 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )
|--
  EX (l_rp: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = 0) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l)))) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 0 l_rp )
  **  (UIntArray.undef_seg rp 0 n )
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l)))) * vl )) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition mpn_mul_1_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l)))) * vl ))
.

Definition mpn_mul_1_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_mul_1_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition mpn_mul_1_entail_wit_2 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl ))) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= cl)) (PreH6 : (cl <= UINT_MAX)) (PreH7 : (((@Zlength Z) (l_rp)) = i)) (PreH8 : (list_within_bound UINT_MOD l_rp )) (PreH9 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH10 : (n > 0)) (PreH11 : (n <= INT_MAX)) (PreH12 : (0 <= vl)) (PreH13 : (vl <= UINT_MAX)) (PreH14 : (((@Zlength Z) (l)) = n)) (PreH15 : (list_within_bound UINT_MOD l )),
  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
|--
  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ ((Znth i l 0) <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (vl >= 0) ”
  &&  “ ((Znth i l 0) >= 0) ”
  &&  “ (cl >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl )) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
.

Definition mpn_mul_1_entail_wit_3 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w0_value)) (PreH2 : (w0_value <= UINT_MAX)) (PreH3 : ((Znth i l 0) <= UINT_MAX)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (vl >= 0)) (PreH6 : ((Znth i l 0) >= 0)) (PreH7 : (cl >= 0)) (PreH8 : (w1_value >= 0)) (PreH9 : (i <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl ))) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= cl)) (PreH17 : (cl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l_rp)) = i)) (PreH19 : (list_within_bound UINT_MOD l_rp )) (PreH20 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH21 : (n > 0)) (PreH22 : (n <= INT_MAX)) (PreH23 : (0 <= vl)) (PreH24 : (vl <= UINT_MAX)) (PreH25 : (((@Zlength Z) (l)) = n)) (PreH26 : (list_within_bound UINT_MOD l )),
  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
|--
  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ ((Znth i l 0) <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (vl >= 0) ”
  &&  “ ((Znth i l 0) >= 0) ”
  &&  “ (cl >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl )) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  (UIntArray.full up n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
.

Definition mpn_mul_1_entail_wit_4 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w1_value)) (PreH2 : (w1_value <= UINT_MAX)) (PreH3 : (w0_value >= 0)) (PreH4 : (0 <= w0_value)) (PreH5 : (w0_value <= UINT_MAX)) (PreH6 : ((Znth i l 0) <= UINT_MAX)) (PreH7 : (w1_value <= UINT_MAX)) (PreH8 : (vl >= 0)) (PreH9 : ((Znth i l 0) >= 0)) (PreH10 : (cl >= 0)) (PreH11 : (w1_value >= 0)) (PreH12 : (i <= INT_MAX)) (PreH13 : (n >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl ))) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= cl)) (PreH20 : (cl <= UINT_MAX)) (PreH21 : (((@Zlength Z) (l_rp)) = i)) (PreH22 : (list_within_bound UINT_MOD l_rp )) (PreH23 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH24 : (n > 0)) (PreH25 : (n <= INT_MAX)) (PreH26 : (0 <= vl)) (PreH27 : (vl <= UINT_MAX)) (PreH28 : (((@Zlength Z) (l)) = n)) (PreH29 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
|--
  EX (l_rp_2: (@list Z)) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp_2)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_rp_2 ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp_2)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp_2 )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_entail_wit_5_1 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  EX (l_rp_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + hpl )) ”
  &&  “ ((0 + hpl ) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_rp_2 ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp_2)) + ((0 + hpl ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l_rp_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (0 <= (((@Zlength Z) (l_rp)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l_rp)) + 1 ) <= ((@Zlength Z) (l))) ”
  &&  “ (0 <= (0 + hpl )) ”
  &&  “ ((0 + hpl ) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) = (((@Zlength Z) (l_rp)) + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) ) ”
  &&  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) + ((0 + hpl ) * (Z.pow (UINT_MOD) ((((@Zlength Z) (l_rp)) + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((((@Zlength Z) (l_rp)) + 1 )) (l)))) * vl )) ”
  &&  emp
).

Definition mpn_mul_1_entail_wit_5_2 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  EX (l_rp_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (unsigned_last_nbits ((1 + hpl )) (32))) ”
  &&  “ ((unsigned_last_nbits ((1 + hpl )) (32)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_rp_2 ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp_2)) + ((unsigned_last_nbits ((1 + hpl )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l_rp_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (0 <= (((@Zlength Z) (l_rp)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l_rp)) + 1 ) <= ((@Zlength Z) (l))) ”
  &&  “ (0 <= (unsigned_last_nbits ((1 + hpl )) (32))) ”
  &&  “ ((unsigned_last_nbits ((1 + hpl )) (32)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) = (((@Zlength Z) (l_rp)) + 1 )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) ) ”
  &&  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) + ((unsigned_last_nbits ((1 + hpl )) (32)) * (Z.pow (UINT_MOD) ((((@Zlength Z) (l_rp)) + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((((@Zlength Z) (l_rp)) + 1 )) (l)))) * vl )) ”
  &&  emp
).

Definition mpn_mul_1_return_wit_1 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (((@Zlength Z) (l_rp)) = i)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH9 : (n > 0)) (PreH10 : (n <= INT_MAX)) (PreH11 : (0 <= vl)) (PreH12 : (vl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  EX (l': (@list Z))  (val': Z) ,
  “ (((@Zlength Z) (l')) = n) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val') ”
  &&  “ ((val' + (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.full rp n l' )
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (((@Zlength Z) (l_rp)) = i)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH9 : (n > 0)) (PreH10 : (n <= INT_MAX)) (PreH11 : (0 <= vl)) (PreH12 : (vl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  emp
).

Definition mpn_mul_1_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (((@Zlength Z) (l_rp)) = i)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH9 : (n > 0)) (PreH10 : (n <= INT_MAX)) (PreH11 : (0 <= vl)) (PreH12 : (vl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (list_within_bound UINT_MOD l )),
  (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl ))
.

Definition mpn_mul_1_partial_solve_wit_1 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (((@Zlength Z) (l_rp)) = i)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH9 : (n > 0)) (PreH10 : (n <= INT_MAX)) (PreH11 : (0 <= vl)) (PreH12 : (vl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((up + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i up i 0 n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_partial_solve_wit_2 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (((@Zlength Z) (l_rp)) = i)) (PreH7 : (list_within_bound UINT_MOD l_rp )) (PreH8 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH9 : (n > 0)) (PreH10 : (n <= INT_MAX)) (PreH11 : (0 <= vl)) (PreH12 : (vl <= UINT_MAX)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_partial_solve_wit_3 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
.

Definition mpn_mul_1_partial_solve_wit_4 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (((@Zlength Z) (l_rp)) = i)) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH13 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH14 : (n > 0)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (((@Zlength Z) (l)) = n)) (PreH19 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits ((lpl + cl )) (32)) < cl) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l_rp)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
.

(*----- Function mpn_sub_1 -----*)

Definition mpn_sub_1_safety_wit_1 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (n > 0)) (PreH5 : (0 <= b)) (PreH6 : (b <= UINT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> b)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_sub_1_safety_wit_2 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> ((Znth 0 l 0) - b ))
  **  (UIntArray.undef_seg rp 1 n )
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth 0 l 0))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 0)
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition mpn_sub_1_safety_wit_3 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> ((Znth 0 l 0) - b ))
  **  (UIntArray.undef_seg rp 1 n )
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth 0 l 0))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_4 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) - b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth 0 l 0))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 1)
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition mpn_sub_1_safety_wit_5 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) - b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth 0 l 0))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "b" ) )) # UInt  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_6 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_7 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 0)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_safety_wit_8 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_1_safety_wit_9 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "cy" ) )) # UInt  |-> 1)
  **  (UIntArray.full ap n l )
  **  ((( &( "a" ) )) # UInt  |-> (Znth i l 0))
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # UInt  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_1_entail_wit_1_1 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
|--
  EX (data_rp_partial_2: (@list Z)) ,
  “ (0 < (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial_2)) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (i + 1 ) data_rp_partial_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))))) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_1_entail_wit_1_1_split_goal_1 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))))) - (0 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b ))
.

Definition mpn_sub_1_entail_wit_1_1_split_goal_2 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))) )
.

Definition mpn_sub_1_entail_wit_1_1_split_goal_3 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l 0) - b_2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_1_entail_wit_1_2 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
|--
  EX (data_rp_partial_2: (@list Z)) ,
  “ (0 < (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial_2)) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (i + 1 ) data_rp_partial_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))))) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_1_entail_wit_1_2_split_goal_1 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))))) - (1 * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) - b ))
.

Definition mpn_sub_1_entail_wit_1_2_split_goal_2 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))) )
.

Definition mpn_sub_1_entail_wit_1_2_split_goal_3 :=
forall (val: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l 0) - b_2 )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_1_entail_wit_2_1 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> ((Znth 0 l 0) - b ))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
|--
  EX (data_rp_partial: (@list Z)) ,
  “ (0 < (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = (0 + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (0 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) - b )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (0 + 1 ) data_rp_partial )
  **  (UIntArray.undef_seg rp (0 + 1 ) n )
) \/
(
forall (val: Z) (rp: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((Znth 0 l 0) - b ) <= UINT_MAX)) (PreH2 : (((Znth 0 l 0) - b ) >= 0)) (PreH3 : ((Znth 0 l 0) >= b)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (n > 0)) (PreH8 : (0 <= b)) (PreH9 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> ((Znth 0 l 0) - b ))
|--
  EX (data_rp_partial: (@list Z)) ,
  “ (0 < (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = (0 + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (0 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) - b )) ”
  &&  (UIntArray.seg rp 0 (0 + 1 ) data_rp_partial )
).

Definition mpn_sub_1_entail_wit_2_2 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) - b )) (32)))
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
|--
  EX (data_rp_partial: (@list Z)) ,
  “ (0 < (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = (0 + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (1 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) - b )) ”
  &&  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 (0 + 1 ) data_rp_partial )
  **  (UIntArray.undef_seg rp (0 + 1 ) n )
) \/
(
forall (val: Z) (rp: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((unsigned_last_nbits (((Znth 0 l 0) - b )) (32)) <= UINT_MAX)) (PreH2 : ((unsigned_last_nbits (((Znth 0 l 0) - b )) (32)) >= 0)) (PreH3 : ((Znth 0 l 0) < b)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (n > 0)) (PreH8 : (0 <= b)) (PreH9 : (b <= UINT_MAX)),
  (((rp + (0 * sizeof(UINT)))) # UInt  |-> (unsigned_last_nbits (((Znth 0 l 0) - b )) (32)))
|--
  EX (data_rp_partial: (@list Z)) ,
  “ (0 < (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = (0 + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (1 * (Z.pow (UINT_MOD) ((0 + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((0 + 1 )) (l)))) - b )) ”
  &&  (UIntArray.seg rp 0 (0 + 1 ) data_rp_partial )
).

Definition mpn_sub_1_return_wit_1 :=
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= 1)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (list_within_bound UINT_MOD data_rp_partial )) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  EX (val': Z) ,
  “ ((val' - (b_2 * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )
) \/
(
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= 1)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (list_within_bound UINT_MOD data_rp_partial )) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
|--
  EX (val': Z) ,
  “ ((val' - (b_2 * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )
).

Definition mpn_sub_1_partial_solve_wit_1 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= b)) (PreH3 : (b <= UINT_MAX)),
  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )
|--
  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_sub_1_partial_solve_wit_2 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH3 : (list_within_bound UINT_MOD l )) (PreH4 : (n > 0)) (PreH5 : (0 <= b)) (PreH6 : (b <= UINT_MAX)),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (((ap + (0 * sizeof(UINT)))) # UInt  |-> (Znth 0 l 0))
  **  (UIntArray.missing_i ap 0 0 n l )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_sub_1_partial_solve_wit_3 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) >= b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ ((Znth 0 l 0) >= b) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (((rp + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
.

Definition mpn_sub_1_partial_solve_wit_4 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z))  (PreH1 : ((Znth 0 l 0) < b)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (n > 0)) (PreH6 : (0 <= b)) (PreH7 : (b <= UINT_MAX)),
  (UIntArray.full ap n l )
  **  (UIntArray.undef_full rp n )
|--
  “ ((Znth 0 l 0) < b) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (((rp + (0 * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp 1 n )
  **  (UIntArray.full ap n l )
.

Definition mpn_sub_1_partial_solve_wit_5 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) >= b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l 0) >= b_2) ”
  &&  “ (i < n) ”
  &&  “ (0 < i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
.

Definition mpn_sub_1_partial_solve_wit_6 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : ((Znth i l 0) < b_2)) (PreH2 : (i < n)) (PreH3 : (0 < i)) (PreH4 : (i <= n)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= 1)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (list_within_bound UINT_MOD data_rp_partial )) (PreH11 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH12 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l 0) < b_2) ”
  &&  “ (i < n) ”
  &&  “ (0 < i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
.

Definition mpn_sub_1_partial_solve_wit_7 :=
forall (val: Z) (rp: Z) (ap: Z) (n: Z) (b: Z) (l: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (b_2: Z)  (PreH1 : (i < n)) (PreH2 : (0 < i)) (PreH3 : (i <= n)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= 1)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (list_within_bound UINT_MOD data_rp_partial )) (PreH10 : ((list_to_Z (UINT_MOD) (l)) = val)) (PreH11 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b ))),
  (UIntArray.full ap n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (0 < i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= 1) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (b_2 * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) - b )) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i ap i 0 n l )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_sub_1_which_implies_wit_1 :=
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
) \/
(
forall (val: Z) (n: Z) (ap: Z) ,
  (mpd_store_Z UINT_MOD ap val n )
|--
  EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = val) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full ap n l )
).

(*----- Function mpn_sub_n -----*)

Definition mpn_sub_n_safety_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_sub_n_safety_wit_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l_a )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l_b )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_sub_n_safety_wit_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_n_safety_wit_4 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 0 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_n_safety_wit_5 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_n_safety_wit_6 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (0 + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_n_safety_wit_7 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_n_safety_wit_8 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 0 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_n_safety_wit_9 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_sub_n_safety_wit_10 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cy" ) )) # UInt  |-> (1 + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_sub_n_entail_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.undef_full rp n )
|--
  EX (data_rp_partial: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = 0) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) )) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 0 data_rp_partial )
  **  (UIntArray.undef_seg rp 0 n )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) - (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) )) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition mpn_sub_n_entail_wit_1_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (((list_to_Z (UINT_MOD) ((@nil Z))) - (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l_b)))) ))
.

Definition mpn_sub_n_entail_wit_1_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_sub_n_entail_wit_1_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z))  (PreH1 : (((@Zlength Z) (l_a)) = n)) (PreH2 : (((@Zlength Z) (l_b)) = n)) (PreH3 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH4 : (list_within_bound UINT_MOD l_a )) (PreH5 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH6 : (list_within_bound UINT_MOD l_b )) (PreH7 : (n >= 0)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition mpn_sub_n_entail_wit_2_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (data_rp_partial_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 0 )) ”
  &&  “ ((0 + 0 ) <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial_2)) - ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 (i + 1 ) data_rp_partial_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) - ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_n_entail_wit_2_1_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) - ((0 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_sub_n_entail_wit_2_1_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
.

Definition mpn_sub_n_entail_wit_2_1_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_n_entail_wit_2_2 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (data_rp_partial_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial_2)) - ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 (i + 1 ) data_rp_partial_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) - ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_n_entail_wit_2_2_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) - ((0 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_sub_n_entail_wit_2_2_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
.

Definition mpn_sub_n_entail_wit_2_2_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_n_entail_wit_2_3 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (data_rp_partial_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 0 )) ”
  &&  “ ((1 + 0 ) <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial_2)) - ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 (i + 1 ) data_rp_partial_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) - ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_n_entail_wit_2_3_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) - ((1 + 0 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_sub_n_entail_wit_2_3_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))) )
.

Definition mpn_sub_n_entail_wit_2_3_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_n_entail_wit_2_4 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
|--
  EX (data_rp_partial_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (1 + 1 )) ”
  &&  “ ((1 + 1 ) <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial_2)) = (i + 1 )) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial_2)) - ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 (i + 1 ) data_rp_partial_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) - ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition mpn_sub_n_entail_wit_2_4_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((list_to_Z (UINT_MOD) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) - ((1 + 1 ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l_b)))) ))
.

Definition mpn_sub_n_entail_wit_2_4_split_goal_2 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (list_within_bound UINT_MOD ((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))) )
.

Definition mpn_sub_n_entail_wit_2_4_split_goal_3 :=
forall (val_a: Z) (val_b: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (((@Zlength Z) (((@app Z) (data_rp_partial) (((@cons Z) ((unsigned_last_nbits (((Znth i l_a 0) - (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) )) (32))) ((@nil Z))))))) = (i + 1 ))
.

Definition mpn_sub_n_return_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= 2)) (PreH6 : (((@Zlength Z) (l_a)) = n)) (PreH7 : (((@Zlength Z) (l_b)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l_a )) (PreH10 : (list_within_bound UINT_MOD l_b )) (PreH11 : (list_within_bound UINT_MOD data_rp_partial )) (PreH12 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH13 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH14 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  EX (val_r: Z) ,
  “ ((val_r - (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r n )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= 2)) (PreH6 : (((@Zlength Z) (l_a)) = n)) (PreH7 : (((@Zlength Z) (l_b)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l_a )) (PreH10 : (list_within_bound UINT_MOD l_b )) (PreH11 : (list_within_bound UINT_MOD data_rp_partial )) (PreH12 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH13 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH14 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i data_rp_partial )
|--
  EX (val_r: Z) ,
  “ ((val_r - (cy * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r n )
).

Definition mpn_sub_n_partial_solve_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z)  (PreH1 : (n >= 0)),
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )
|--
  “ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )
.

Definition mpn_sub_n_partial_solve_wit_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= 2)) (PreH6 : (((@Zlength Z) (l_a)) = n)) (PreH7 : (((@Zlength Z) (l_b)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l_a )) (PreH10 : (list_within_bound UINT_MOD l_b )) (PreH11 : (list_within_bound UINT_MOD data_rp_partial )) (PreH12 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH13 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH14 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) )) ”
  &&  (((ap + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_a 0))
  **  (UIntArray.missing_i ap i 0 n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_sub_n_partial_solve_wit_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= cy)) (PreH5 : (cy <= 2)) (PreH6 : (((@Zlength Z) (l_a)) = n)) (PreH7 : (((@Zlength Z) (l_b)) = n)) (PreH8 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH9 : (list_within_bound UINT_MOD l_a )) (PreH10 : (list_within_bound UINT_MOD l_b )) (PreH11 : (list_within_bound UINT_MOD data_rp_partial )) (PreH12 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH13 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH14 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) )) ”
  &&  (((bp + (i * sizeof(UINT)))) # UInt  |-> (Znth i l_b 0))
  **  (UIntArray.missing_i bp i 0 n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_sub_n_partial_solve_wit_4 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32))) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
.

Definition mpn_sub_n_partial_solve_wit_5 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32))) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) >= cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
.

Definition mpn_sub_n_partial_solve_wit_6 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l_a 0) >= (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32))) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
.

Definition mpn_sub_n_partial_solve_wit_7 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) (l_a: (@list Z)) (l_b: (@list Z)) (data_rp_partial: (@list Z)) (i: Z) (cy: Z)  (PreH1 : ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)))) (PreH2 : ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= 2)) (PreH8 : (((@Zlength Z) (l_a)) = n)) (PreH9 : (((@Zlength Z) (l_b)) = n)) (PreH10 : (((@Zlength Z) (data_rp_partial)) = i)) (PreH11 : (list_within_bound UINT_MOD l_a )) (PreH12 : (list_within_bound UINT_MOD l_b )) (PreH13 : (list_within_bound UINT_MOD data_rp_partial )) (PreH14 : ((list_to_Z (UINT_MOD) (l_a)) = val_a)) (PreH15 : ((list_to_Z (UINT_MOD) (l_b)) = val_b)) (PreH16 : (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) ))),
  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((Znth i l_a 0) < (unsigned_last_nbits (((Znth i l_b 0) + cy )) (32))) ”
  &&  “ ((unsigned_last_nbits (((Znth i l_b 0) + cy )) (32)) < cy) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= 2) ”
  &&  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ (((@Zlength Z) (data_rp_partial)) = i) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  “ (list_within_bound UINT_MOD data_rp_partial ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (((list_to_Z (UINT_MOD) (data_rp_partial)) - (cy * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_a)))) - (list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l_b)))) )) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full bp n l_b )
  **  (UIntArray.full ap n l_a )
  **  (UIntArray.seg rp 0 i data_rp_partial )
.

Definition mpn_sub_n_which_implies_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
) \/
(
forall (val_a: Z) (val_b: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
|--
  EX (l_a: (@list Z))  (l_b: (@list Z)) ,
  “ (((@Zlength Z) (l_a)) = n) ”
  &&  “ (((@Zlength Z) (l_b)) = n) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_a)) = val_a) ”
  &&  “ (list_within_bound UINT_MOD l_a ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_b)) = val_b) ”
  &&  “ (list_within_bound UINT_MOD l_b ) ”
  &&  (UIntArray.full ap n l_a )
  **  (UIntArray.full bp n l_b )
).

(*----- Function mpn_sub -----*)

Definition mpn_sub_safety_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z))  (PreH1 : (an > bn)) (PreH2 : ((an - bn ) > 0)) (PreH3 : (an > bn)) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT_MAX)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an >= INT_MIN)) (PreH9 : (bn >= INT_MIN)) (PreH10 : (((@Zlength Z) (l_r)) = bn)) (PreH11 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH12 : (list_within_bound UINT_MOD l_r )) (PreH13 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH14 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH15 : (an >= bn)) (PreH16 : (an > 0)) (PreH17 : (bn >= 0)),
  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ ((an - bn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (an - bn )) ”
.

Definition mpn_sub_entail_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z))  (PreH1 : (((@Zlength Z) (l_r)) = bn)) (PreH2 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH3 : (list_within_bound UINT_MOD l_r )) (PreH4 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH5 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH6 : (an >= bn)) (PreH7 : (an > 0)) (PreH8 : (bn >= 0)),
  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b )) ”
  &&  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
.

Definition mpn_sub_entail_wit_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z))  (PreH1 : (an > bn)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (an >= INT_MIN)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (((@Zlength Z) (l_r)) = bn)) (PreH9 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH10 : (list_within_bound UINT_MOD l_r )) (PreH11 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH12 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH13 : (an >= bn)) (PreH14 : (an > 0)) (PreH15 : (bn >= 0)),
  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
|--
  “ (an > bn) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (an > bn) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b )) ”
  &&  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
.

Definition mpn_sub_return_wit_1 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z)) (retval_2: Z) (val': Z)  (PreH1 : ((val' - (retval_2 * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_hi - retval ))) (PreH2 : (an > bn)) (PreH3 : ((an - bn ) > 0)) (PreH4 : (an > bn)) (PreH5 : (0 <= retval)) (PreH6 : (retval <= UINT_MAX)) (PreH7 : (an <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (an >= INT_MIN)) (PreH10 : (bn >= INT_MIN)) (PreH11 : (((@Zlength Z) (l_r)) = bn)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH15 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH16 : (an >= bn)) (PreH17 : (an > 0)) (PreH18 : (bn >= 0)),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (retval_2 * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z)) (retval_2: Z) (val': Z)  (PreH1 : ((val' - (retval_2 * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_hi - retval ))) (PreH2 : (an > bn)) (PreH3 : ((an - bn ) > 0)) (PreH4 : (an > bn)) (PreH5 : (0 <= retval)) (PreH6 : (retval <= UINT_MAX)) (PreH7 : (an <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (an >= INT_MIN)) (PreH10 : (bn >= INT_MIN)) (PreH11 : (((@Zlength Z) (l_r)) = bn)) (PreH12 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH13 : (list_within_bound UINT_MOD l_r )) (PreH14 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH15 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH16 : (an >= bn)) (PreH17 : (an > 0)) (PreH18 : (bn >= 0)),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (retval_2 * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
).

Definition mpn_sub_return_wit_2 :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z))  (PreH1 : (an <= bn)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (an >= INT_MIN)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (((@Zlength Z) (l_r)) = bn)) (PreH9 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH10 : (list_within_bound UINT_MOD l_r )) (PreH11 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH12 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH13 : (an >= bn)) (PreH14 : (an > 0)) (PreH15 : (bn >= 0)),
  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z))  (PreH1 : (an <= bn)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= UINT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (an >= INT_MIN)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (((@Zlength Z) (l_r)) = bn)) (PreH9 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH10 : (list_within_bound UINT_MOD l_r )) (PreH11 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH12 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH13 : (an >= bn)) (PreH14 : (an > 0)) (PreH15 : (bn >= 0)),
  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
).

Definition mpn_sub_partial_solve_wit_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an > 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
|--
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
.

Definition mpn_sub_partial_solve_wit_2 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z)  (PreH1 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
|--
  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (UIntArray.undef_full rp an )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_sub_partial_solve_wit_3 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z)  (PreH1 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)),
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  “ (bn >= 0) ”
  &&  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
.

Definition mpn_sub_partial_solve_wit_4 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z)  (PreH1 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH2 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
|--
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b )) ”
  &&  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
.

Definition mpn_sub_partial_solve_wit_5 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_lo: Z) (val_a_hi: Z) (retval: Z) (val_r: Z) (l_r: (@list Z))  (PreH1 : (an > bn)) (PreH2 : ((an - bn ) > 0)) (PreH3 : (an > bn)) (PreH4 : (0 <= retval)) (PreH5 : (retval <= UINT_MAX)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an >= INT_MIN)) (PreH9 : (bn >= INT_MIN)) (PreH10 : (((@Zlength Z) (l_r)) = bn)) (PreH11 : ((list_to_Z (UINT_MOD) (l_r)) = val_r)) (PreH12 : (list_within_bound UINT_MOD l_r )) (PreH13 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b ))) (PreH14 : (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH15 : (an >= bn)) (PreH16 : (an > 0)) (PreH17 : (bn >= 0)),
  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
|--
  “ ((an - bn ) > 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an > bn) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (an > bn) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  “ ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_lo - val_b )) ”
  &&  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (UIntArray.full rp bn l_r )
  **  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_sub_which_implies_wit_1 :=
(
forall (val_a: Z) (an: Z) (bn: Z) (ap: Z)  (PreH1 : (an >= bn)) (PreH2 : (an > 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_lo: Z)  (val_a_hi: Z) ,
  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
) \/
(
forall (val_a: Z) (an: Z) (bn: Z) (ap: Z)  (PreH1 : (an >= bn)) (PreH2 : (an > 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_lo: Z)  (val_a_hi: Z) ,
  “ (val_a = (val_a_lo + (val_a_hi * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_lo bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_hi (an - bn ) )
).

Definition mpn_sub_which_implies_wit_2 :=
(
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
) \/
(
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
).

Definition mpn_sub_which_implies_wit_2_split_goal_spatial :=
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
.

Definition mpn_sub_which_implies_wit_3 :=
(
forall (val_r_out: Z) (bn: Z) (rp: Z) ,
  (mpd_store_Z UINT_MOD rp val_r_out bn )
|--
  EX (l_r: (@list Z)) ,
  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r_out) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  (UIntArray.full rp bn l_r )
) \/
(
forall (val_r_out: Z) (bn: Z) (rp: Z) ,
  (mpd_store_Z UINT_MOD rp val_r_out bn )
|--
  EX (l_r: (@list Z)) ,
  “ (((@Zlength Z) (l_r)) = bn) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_r)) = val_r_out) ”
  &&  “ (list_within_bound UINT_MOD l_r ) ”
  &&  (UIntArray.full rp bn l_r )
).

(*----- Function mpz_clear -----*)

Definition mpz_clear_return_wit_1 :=
forall (n: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap <> 0)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
|--
  EX (size_2: Z)  (cap_2: Z)  (ptr_2: Z) ,
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
.

Definition mpz_clear_return_wit_2 :=
(
forall (n: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap = 0)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
|--
  EX (size_2: Z)  (cap_2: Z)  (ptr_2: Z) ,
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
) \/
(
forall (n: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap = 0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
|--
  TT && emp 
).

Definition mpz_clear_return_wit_2_split_goal_spatial :=
forall (n: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap = 0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
|--
  TT && emp 
.

Definition mpz_clear_partial_solve_wit_1 :=
forall (n: Z) (r: Z) ,
  (store_Z r n )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
.

Definition mpz_clear_partial_solve_wit_2 :=
forall (n: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap <> 0)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
|--
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
.

(*----- Function mpz_realloc -----*)

Definition mpz_realloc_safety_wit_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z)  (PreH1 : (size >= cap)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (old)) <= cap)) (PreH6 : (same_sign n old )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_realloc_safety_wit_2 :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_realloc_safety_wit_3 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_realloc_return_wit_1 :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
).

Definition mpz_realloc_return_wit_1_split_goal_spatial :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
.

Definition mpz_realloc_return_wit_2 :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
.

Definition mpz_realloc_return_wit_3 :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (0 = old) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
).

Definition mpz_realloc_return_wit_3_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (0 = old) ”
.

Definition mpz_realloc_return_wit_3_split_goal_spatial :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
.

Definition mpz_realloc_return_wit_4 :=
(
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  TT && emp 
|--
  “ (0 = old) ”
  &&  emp
).

Definition mpz_realloc_return_wit_4_split_goal_1 :=
forall (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (0 = old)
.

Definition mpz_realloc_partial_solve_wit_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z)  (PreH1 : (size >= cap)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (old)) <= cap)) (PreH6 : (same_sign n old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_2_pure :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= cap) ”
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= cap) ”
).

Definition mpz_realloc_partial_solve_wit_2_pure_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= cap) ”
.

Definition mpz_realloc_partial_solve_wit_2_aux :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (cap >= 0) ”
  &&  “ (retval >= cap) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_2 := mpz_realloc_partial_solve_wit_2_pure -> mpz_realloc_partial_solve_wit_2_aux.

Definition mpz_realloc_partial_solve_wit_3_pure :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
).

Definition mpz_realloc_partial_solve_wit_3_pure_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
.

Definition mpz_realloc_partial_solve_wit_3_aux :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_3 := mpz_realloc_partial_solve_wit_3_pure -> mpz_realloc_partial_solve_wit_3_aux.

Definition mpz_realloc_partial_solve_wit_4_pure :=
(
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (old <= INT_MAX) ”
  &&  “ (INT_MIN < old) ”
) \/
(
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
).

Definition mpz_realloc_partial_solve_wit_4_pure_split_goal_1 :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
.

Definition mpz_realloc_partial_solve_wit_4_aux :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
  &&  “ (old <= INT_MAX) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
.

Definition mpz_realloc_partial_solve_wit_4 := mpz_realloc_partial_solve_wit_4_pure -> mpz_realloc_partial_solve_wit_4_aux.

Definition mpz_realloc_partial_solve_wit_5_pure :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (old <= INT_MAX) ”
  &&  “ (INT_MIN < old) ”
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
).

Definition mpz_realloc_partial_solve_wit_5_pure_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
.

Definition mpz_realloc_partial_solve_wit_5_aux :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
  &&  “ (old <= INT_MAX) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap = 0) ”
  &&  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
.

Definition mpz_realloc_partial_solve_wit_5 := mpz_realloc_partial_solve_wit_5_pure -> mpz_realloc_partial_solve_wit_5_aux.

(*----- Function mrz_realloc_if -----*)

Definition mrz_realloc_if_return_wit_1 :=
(
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (z: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  EX (z__mp_alloc: Z) ,
  “ (same_sign m old ) ”
  &&  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) (Z.max (n) (cap)) )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
  &&  “ (cap = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) (Z.max (n) (cap)) )
).

Definition mrz_realloc_if_return_wit_1_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_1_split_goal_2 :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_1_split_goal_spatial :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) (Z.max (n) (cap)) )
.

Definition mrz_realloc_if_return_wit_2 :=
(
forall (old: Z) (cap: Z) (m: Z) (z: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
|--
  EX (z__mp_alloc: Z) ,
  “ (same_sign m old ) ”
  &&  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
) \/
(
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
  &&  “ (r__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
).

Definition mrz_realloc_if_return_wit_2_split_goal_1 :=
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_2_split_goal_2 :=
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_2_split_goal_spatial :=
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
.

Definition mrz_realloc_if_partial_solve_wit_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (z: Z) (n: Z)  (PreH1 : (n > cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (n >= cap) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign m old ) ”
  &&  “ (n > cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign m old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

(*----- Function mpz_sgn -----*)

Definition mpz_sgn_safety_wit_1 :=
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "u" ) )) # Ptr  |-> u)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sgn_return_wit_1 :=
(
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : (retval = (-1))) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (n < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z u n )
) \/
(
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : (retval = (-1))) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (n < 0) ”
  &&  emp
).

Definition mpz_sgn_return_wit_1_split_goal_1 :=
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : (retval = (-1))) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  (n < 0)
.

Definition mpz_sgn_return_wit_2 :=
(
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size = 0)) (PreH2 : (retval = 0)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (n = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z u n )
) \/
(
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size = 0)) (PreH2 : (retval = 0)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (n = 0) ”
  &&  emp
).

Definition mpz_sgn_return_wit_2_split_goal_1 :=
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size = 0)) (PreH2 : (retval = 0)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  (n = 0)
.

Definition mpz_sgn_return_wit_3 :=
(
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size > 0)) (PreH2 : (retval = 1)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (n > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z u n )
) \/
(
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size > 0)) (PreH2 : (retval = 1)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (n > 0) ”
  &&  emp
).

Definition mpz_sgn_return_wit_3_split_goal_1 :=
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size > 0)) (PreH2 : (retval = 1)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  (n > 0)
.

Definition mpz_sgn_partial_solve_wit_1 :=
forall (n: Z) (u: Z) ,
  (store_Z u n )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_sgn_partial_solve_wit_2 :=
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

(*----- Function mpz_swap -----*)

Definition mpz_swap_return_wit_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
|--
  (store_Z u m )
  **  (store_Z v n )
.

Definition mpz_swap_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) ,
  (store_Z u n )
  **  (store_Z v m )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z)  (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
.

Definition mpz_swap_partial_solve_wit_2 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
|--
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
.

Definition mpz_swap_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
|--
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
.

(*----- Function mpz_abs_add -----*)

Definition mpz_abs_add_safety_wit_1 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : ((Zabs (rsize)) <= rcap)) (PreH10 : (same_sign l rsize )) (PreH11 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((an + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (an + 1 )) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : ((Zabs (rsize)) <= rcap)) (PreH10 : (same_sign l rsize )) (PreH11 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((an + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (an + 1 )) ”
).

Definition mpz_abs_add_safety_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : ((Zabs (rsize)) <= rcap)) (PreH10 : (same_sign l rsize )) (PreH11 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((an + 1 ) <= INT_MAX) ”
.

Definition mpz_abs_add_safety_wit_1_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : ((Zabs (rsize)) <= rcap)) (PreH10 : (same_sign l rsize )) (PreH11 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((INT_MIN) <= (an + 1 )) ”
.

Definition mpz_abs_add_safety_wit_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : ((Zabs (rsize)) <= rcap)) (PreH10 : (same_sign l rsize )) (PreH11 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_abs_add_entail_wit_1_1 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (Zabs (size_2)))) (PreH3 : (same_sign m size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  EX (n_new: Z)  (m_new: Z)  (aptr: Z)  (bptr: Z)  (asize: Z)  (bsize: Z)  (acap: Z)  (bcap: Z)  (rptr: Z)  (rsize: Z)  (rcap: Z) ,
  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (b) (n_new))) (((@cons (Z * Z)) ((Prod2 (a) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  “ (retval_2 >= retval) ”
  &&  “ (retval_2 = (Zabs (asize))) ”
  &&  “ (retval = (Zabs (bsize))) ”
  &&  “ (retval_2 <= acap) ”
  &&  “ (retval <= bcap) ”
  &&  “ (same_sign n_new asize ) ”
  &&  “ (same_sign m_new bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr retval_2 acap )
  **  (UIntArray.undef_seg bptr retval bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) retval_2 )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) retval )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval < retval_2)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (cap_3 >= 0) ”
  &&  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (b) (m))) (((@cons (Z * Z)) ((Prod2 (a) (n))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  emp
).

Definition mpz_abs_add_entail_wit_1_1_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval < retval_2)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (cap_3 >= 0)
.

Definition mpz_abs_add_entail_wit_1_1_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval < retval_2)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (b) (m))) (((@cons (Z * Z)) ((Prod2 (a) (n))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )
.

Definition mpz_abs_add_entail_wit_1_2 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = (Zabs (size_2)))) (PreH3 : (same_sign m size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  EX (n_new: Z)  (m_new: Z)  (aptr: Z)  (bptr: Z)  (asize: Z)  (bsize: Z)  (acap: Z)  (bcap: Z)  (rptr: Z)  (rsize: Z)  (rcap: Z) ,
  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a) (n_new))) (((@cons (Z * Z)) ((Prod2 (b) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  “ (retval >= retval_2) ”
  &&  “ (retval = (Zabs (asize))) ”
  &&  “ (retval_2 = (Zabs (bsize))) ”
  &&  “ (retval <= acap) ”
  &&  “ (retval_2 <= bcap) ”
  &&  “ (same_sign n_new asize ) ”
  &&  “ (same_sign m_new bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr retval acap )
  **  (UIntArray.undef_seg bptr retval_2 bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) retval_2 )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval >= retval_2)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (cap_3 >= 0) ”
  &&  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  emp
).

Definition mpz_abs_add_entail_wit_1_2_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval >= retval_2)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (cap_3 >= 0)
.

Definition mpz_abs_add_entail_wit_1_2_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval >= retval_2)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )
.

Definition mpz_abs_add_entail_wit_2 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max ((an + 1 )) (rcap)))) (PreH3 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH4 : (an >= bn)) (PreH5 : (an = (Zabs (asize)))) (PreH6 : (bn = (Zabs (bsize)))) (PreH7 : (an <= acap)) (PreH8 : (bn <= bcap)) (PreH9 : (same_sign n_new asize )) (PreH10 : (same_sign m_new bsize )) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (same_sign l rsize )) (PreH13 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max ((an + 1 )) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
|--
  EX (n_new_2: Z)  (m_new_2: Z)  (aptr_2: Z)  (bptr_2: Z)  (asize_2: Z)  (bsize_2: Z)  (acap_2: Z)  (bcap_2: Z)  (rsize_2: Z)  (rcap_2: Z)  (r__mp_alloc: Z)  (r__mp_d: Z) ,
  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new_2))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new_2))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  “ (an >= bn) ”
  &&  “ (an = (Zabs (asize_2))) ”
  &&  “ (bn = (Zabs (bsize_2))) ”
  &&  “ (an <= acap_2) ”
  &&  “ (bn <= bcap_2) ”
  &&  “ (same_sign n_new_2 asize_2 ) ”
  &&  “ (same_sign m_new_2 bsize_2 ) ”
  &&  “ (same_sign l rsize_2 ) ”
  &&  “ ((Zabs (rsize_2)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  “ (r__mp_d = retval) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize_2)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr_2)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize_2)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap_2)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr_2)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize_2)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap_2)
  **  (UIntArray.undef_seg aptr_2 an acap_2 )
  **  (UIntArray.undef_seg bptr_2 bn bcap_2 )
  **  (mpd_store_Z_compact UINT_MOD aptr_2 (Zabs (n_new_2)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr_2 (Zabs (m_new_2)) bn )
  **  (UIntArray.undef_full retval an )
  **  (UIntArray.undef_seg retval an (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max ((an + 1 )) (rcap)))) (PreH3 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH4 : (an >= bn)) (PreH5 : (an = (Zabs (asize)))) (PreH6 : (bn = (Zabs (bsize)))) (PreH7 : (an <= acap)) (PreH8 : (bn <= bcap)) (PreH9 : (same_sign n_new asize )) (PreH10 : (same_sign m_new bsize )) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (same_sign l rsize )) (PreH13 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max ((an + 1 )) (rcap)) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
|--
  EX (n_new_2: Z)  (m_new_2: Z)  (rcap_2: Z) ,
  “ (z__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  “ (z__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new_2))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new_2))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  “ (an >= bn) ”
  &&  “ (an = (Zabs (asize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (an <= acap) ”
  &&  “ (bn <= bcap) ”
  &&  “ (same_sign n_new_2 asize ) ”
  &&  “ (same_sign m_new_2 bsize ) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new_2)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new_2)) bn )
  **  (UIntArray.undef_full retval an )
  **  (UIntArray.undef_seg retval an (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2)) )
).

Definition mpz_abs_add_return_wit_1 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n_new)) + (Zabs (m_new)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m_new)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n_new)) an )) (PreH4 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH5 : (an >= bn)) (PreH6 : (an = (Zabs (asize)))) (PreH7 : (bn = (Zabs (bsize)))) (PreH8 : (an <= acap)) (PreH9 : (bn <= bcap)) (PreH10 : (same_sign n_new asize )) (PreH11 : (same_sign m_new bsize )) (PreH12 : (same_sign l rsize )) (PreH13 : ((Zabs (rsize)) <= rcap)) (PreH14 : (rcap >= 0)) (PreH15 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH16 : (r__mp_d = rp)) (PreH17 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH18 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (((rp + (an * sizeof(UINT)))) # UInt  |-> retval)
  **  (UIntArray.undef_seg rp (an + 1 ) (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
  **  (mpd_store_Z UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) (signed_last_nbits (((unsigned_last_nbits (an) (32)) + retval )) (32)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (retval <= UINT_MAX)) (PreH2 : (retval >= 0)) (PreH3 : (bcap <= INT_MAX)) (PreH4 : (bsize <= INT_MAX)) (PreH5 : (acap <= INT_MAX)) (PreH6 : (asize <= INT_MAX)) (PreH7 : (r__mp_alloc <= INT_MAX)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (acap >= INT_MIN)) (PreH12 : (asize >= INT_MIN)) (PreH13 : (r__mp_alloc >= INT_MIN)) (PreH14 : (rsize >= INT_MIN)) (PreH15 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n_new)) + (Zabs (m_new)) ))) (PreH16 : (is_compact_Z UINT_MOD (Zabs (m_new)) bn )) (PreH17 : (is_compact_Z UINT_MOD (Zabs (n_new)) an )) (PreH18 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH19 : (an >= bn)) (PreH20 : (an = (Zabs (asize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (an <= acap)) (PreH23 : (bn <= bcap)) (PreH24 : (same_sign n_new asize )) (PreH25 : (same_sign m_new bsize )) (PreH26 : (same_sign l rsize )) (PreH27 : ((Zabs (rsize)) <= rcap)) (PreH28 : (rcap >= 0)) (PreH29 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH30 : (r__mp_d = rp)) (PreH31 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH32 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (((rp + (an * sizeof(UINT)))) # UInt  |-> retval)
  **  (UIntArray.undef_seg rp (an + 1 ) (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
  **  (mpd_store_Z UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) (signed_last_nbits (((unsigned_last_nbits (an) (32)) + retval )) (32)) )
).

Definition mpz_abs_add_return_wit_1_split_goal_spatial :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (retval <= UINT_MAX)) (PreH2 : (retval >= 0)) (PreH3 : (bcap <= INT_MAX)) (PreH4 : (bsize <= INT_MAX)) (PreH5 : (acap <= INT_MAX)) (PreH6 : (asize <= INT_MAX)) (PreH7 : (r__mp_alloc <= INT_MAX)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (acap >= INT_MIN)) (PreH12 : (asize >= INT_MIN)) (PreH13 : (r__mp_alloc >= INT_MIN)) (PreH14 : (rsize >= INT_MIN)) (PreH15 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n_new)) + (Zabs (m_new)) ))) (PreH16 : (is_compact_Z UINT_MOD (Zabs (m_new)) bn )) (PreH17 : (is_compact_Z UINT_MOD (Zabs (n_new)) an )) (PreH18 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH19 : (an >= bn)) (PreH20 : (an = (Zabs (asize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (an <= acap)) (PreH23 : (bn <= bcap)) (PreH24 : (same_sign n_new asize )) (PreH25 : (same_sign m_new bsize )) (PreH26 : (same_sign l rsize )) (PreH27 : ((Zabs (rsize)) <= rcap)) (PreH28 : (rcap >= 0)) (PreH29 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH30 : (r__mp_d = rp)) (PreH31 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH32 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (((rp + (an * sizeof(UINT)))) # UInt  |-> retval)
  **  (UIntArray.undef_seg rp (an + 1 ) (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
  **  (mpd_store_Z UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) (signed_last_nbits (((unsigned_last_nbits (an) (32)) + retval )) (32)) )
.

Definition mpz_abs_add_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) ,
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_abs_add_partial_solve_wit_2_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_abs_add_partial_solve_wit_2_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_abs_add_partial_solve_wit_2_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_abs_add_partial_solve_wit_2 := mpz_abs_add_partial_solve_wit_2_pure -> mpz_abs_add_partial_solve_wit_2_aux.

Definition mpz_abs_add_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (same_sign n size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_add_partial_solve_wit_4_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (size_2 <= INT_MAX) ”
  &&  “ (INT_MIN < size_2) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap_2 <= INT_MAX)) (PreH5 : (size_2 <= INT_MAX)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap >= INT_MIN)) (PreH8 : (size >= INT_MIN)) (PreH9 : (cap_2 >= INT_MIN)) (PreH10 : (size_2 >= INT_MIN)) (PreH11 : (same_sign m size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign n size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
).

Definition mpz_abs_add_partial_solve_wit_4_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap_2 <= INT_MAX)) (PreH5 : (size_2 <= INT_MAX)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap >= INT_MIN)) (PreH8 : (size >= INT_MIN)) (PreH9 : (cap_2 >= INT_MIN)) (PreH10 : (size_2 >= INT_MIN)) (PreH11 : (same_sign m size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign n size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
.

Definition mpz_abs_add_partial_solve_wit_4_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
  &&  “ (size_2 <= INT_MAX) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_add_partial_solve_wit_4 := mpz_abs_add_partial_solve_wit_4_pure -> mpz_abs_add_partial_solve_wit_4_aux.

Definition mpz_abs_add_partial_solve_wit_5 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (Zabs (size_2)))) (PreH3 : (same_sign m size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ (retval < retval_2) ”
  &&  “ (retval_2 = (Zabs (size_2))) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_add_partial_solve_wit_6 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (Zabs (size_2)))) (PreH3 : (same_sign m size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ (retval < retval_2) ”
  &&  “ (retval_2 = (Zabs (size_2))) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_add_partial_solve_wit_7_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : ((Zabs (rsize)) <= rcap)) (PreH10 : (same_sign l rsize )) (PreH11 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((an + 1 ) <= INT_MAX) ”
  &&  “ ((an + 1 ) >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (bcap <= INT_MAX)) (PreH4 : (bsize <= INT_MAX)) (PreH5 : (acap <= INT_MAX)) (PreH6 : (asize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an <= INT_MAX)) (PreH9 : (rcap >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bcap >= INT_MIN)) (PreH12 : (bsize >= INT_MIN)) (PreH13 : (acap >= INT_MIN)) (PreH14 : (asize >= INT_MIN)) (PreH15 : (bn >= INT_MIN)) (PreH16 : (an >= INT_MIN)) (PreH17 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH18 : (an >= bn)) (PreH19 : (an = (Zabs (asize)))) (PreH20 : (bn = (Zabs (bsize)))) (PreH21 : (an <= acap)) (PreH22 : (bn <= bcap)) (PreH23 : (same_sign n_new asize )) (PreH24 : (same_sign m_new bsize )) (PreH25 : ((Zabs (rsize)) <= rcap)) (PreH26 : (same_sign l rsize )) (PreH27 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((an + 1 ) >= 0) ”
  &&  “ ((an + 1 ) <= INT_MAX) ”
).

Definition mpz_abs_add_partial_solve_wit_7_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (bcap <= INT_MAX)) (PreH4 : (bsize <= INT_MAX)) (PreH5 : (acap <= INT_MAX)) (PreH6 : (asize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an <= INT_MAX)) (PreH9 : (rcap >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bcap >= INT_MIN)) (PreH12 : (bsize >= INT_MIN)) (PreH13 : (acap >= INT_MIN)) (PreH14 : (asize >= INT_MIN)) (PreH15 : (bn >= INT_MIN)) (PreH16 : (an >= INT_MIN)) (PreH17 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH18 : (an >= bn)) (PreH19 : (an = (Zabs (asize)))) (PreH20 : (bn = (Zabs (bsize)))) (PreH21 : (an <= acap)) (PreH22 : (bn <= bcap)) (PreH23 : (same_sign n_new asize )) (PreH24 : (same_sign m_new bsize )) (PreH25 : ((Zabs (rsize)) <= rcap)) (PreH26 : (same_sign l rsize )) (PreH27 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((an + 1 ) >= 0) ”
.

Definition mpz_abs_add_partial_solve_wit_7_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (bcap <= INT_MAX)) (PreH4 : (bsize <= INT_MAX)) (PreH5 : (acap <= INT_MAX)) (PreH6 : (asize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an <= INT_MAX)) (PreH9 : (rcap >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bcap >= INT_MIN)) (PreH12 : (bsize >= INT_MIN)) (PreH13 : (acap >= INT_MIN)) (PreH14 : (asize >= INT_MIN)) (PreH15 : (bn >= INT_MIN)) (PreH16 : (an >= INT_MIN)) (PreH17 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH18 : (an >= bn)) (PreH19 : (an = (Zabs (asize)))) (PreH20 : (bn = (Zabs (bsize)))) (PreH21 : (an <= acap)) (PreH22 : (bn <= bcap)) (PreH23 : (same_sign n_new asize )) (PreH24 : (same_sign m_new bsize )) (PreH25 : ((Zabs (rsize)) <= rcap)) (PreH26 : (same_sign l rsize )) (PreH27 : (rcap >= 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ ((an + 1 ) <= INT_MAX) ”
.

Definition mpz_abs_add_partial_solve_wit_7_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : ((Zabs (rsize)) <= rcap)) (PreH10 : (same_sign l rsize )) (PreH11 : (rcap >= 0)),
  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((an + 1 ) >= 0) ”
  &&  “ ((an + 1 ) <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  “ (an >= bn) ”
  &&  “ (an = (Zabs (asize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (an <= acap) ”
  &&  “ (bn <= bcap) ”
  &&  “ (same_sign n_new asize ) ”
  &&  “ (same_sign m_new bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
.

Definition mpz_abs_add_partial_solve_wit_7 := mpz_abs_add_partial_solve_wit_7_pure -> mpz_abs_add_partial_solve_wit_7_aux.

Definition mpz_abs_add_partial_solve_wit_8_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : (same_sign l rsize )) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (rcap >= 0)) (PreH12 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH13 : (r__mp_d = rp)) (PreH14 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH15 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
|--
  “ (bn >= 0) ”
  &&  “ (an >= 0) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (acap <= INT_MAX)) (PreH4 : (asize <= INT_MAX)) (PreH5 : (r__mp_alloc <= INT_MAX)) (PreH6 : (rsize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (acap >= INT_MIN)) (PreH12 : (asize >= INT_MIN)) (PreH13 : (r__mp_alloc >= INT_MIN)) (PreH14 : (rsize >= INT_MIN)) (PreH15 : (bn >= INT_MIN)) (PreH16 : (an >= INT_MIN)) (PreH17 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH18 : (an >= bn)) (PreH19 : (an = (Zabs (asize)))) (PreH20 : (bn = (Zabs (bsize)))) (PreH21 : (an <= acap)) (PreH22 : (bn <= bcap)) (PreH23 : (same_sign n_new asize )) (PreH24 : (same_sign m_new bsize )) (PreH25 : (same_sign l rsize )) (PreH26 : ((Zabs (rsize)) <= rcap)) (PreH27 : (rcap >= 0)) (PreH28 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH29 : (r__mp_d = rp)) (PreH30 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH31 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
|--
  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
).

Definition mpz_abs_add_partial_solve_wit_8_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (acap <= INT_MAX)) (PreH4 : (asize <= INT_MAX)) (PreH5 : (r__mp_alloc <= INT_MAX)) (PreH6 : (rsize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (acap >= INT_MIN)) (PreH12 : (asize >= INT_MIN)) (PreH13 : (r__mp_alloc >= INT_MIN)) (PreH14 : (rsize >= INT_MIN)) (PreH15 : (bn >= INT_MIN)) (PreH16 : (an >= INT_MIN)) (PreH17 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH18 : (an >= bn)) (PreH19 : (an = (Zabs (asize)))) (PreH20 : (bn = (Zabs (bsize)))) (PreH21 : (an <= acap)) (PreH22 : (bn <= bcap)) (PreH23 : (same_sign n_new asize )) (PreH24 : (same_sign m_new bsize )) (PreH25 : (same_sign l rsize )) (PreH26 : ((Zabs (rsize)) <= rcap)) (PreH27 : (rcap >= 0)) (PreH28 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH29 : (r__mp_d = rp)) (PreH30 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH31 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
|--
  “ (an >= 0) ”
.

Definition mpz_abs_add_partial_solve_wit_8_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (acap <= INT_MAX)) (PreH4 : (asize <= INT_MAX)) (PreH5 : (r__mp_alloc <= INT_MAX)) (PreH6 : (rsize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (acap >= INT_MIN)) (PreH12 : (asize >= INT_MIN)) (PreH13 : (r__mp_alloc >= INT_MIN)) (PreH14 : (rsize >= INT_MIN)) (PreH15 : (bn >= INT_MIN)) (PreH16 : (an >= INT_MIN)) (PreH17 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH18 : (an >= bn)) (PreH19 : (an = (Zabs (asize)))) (PreH20 : (bn = (Zabs (bsize)))) (PreH21 : (an <= acap)) (PreH22 : (bn <= bcap)) (PreH23 : (same_sign n_new asize )) (PreH24 : (same_sign m_new bsize )) (PreH25 : (same_sign l rsize )) (PreH26 : ((Zabs (rsize)) <= rcap)) (PreH27 : (rcap >= 0)) (PreH28 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH29 : (r__mp_d = rp)) (PreH30 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH31 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "cy" ) )) # UInt  |->_)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
|--
  “ (bn >= 0) ”
.

Definition mpz_abs_add_partial_solve_wit_8_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z)  (PreH1 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH2 : (an >= bn)) (PreH3 : (an = (Zabs (asize)))) (PreH4 : (bn = (Zabs (bsize)))) (PreH5 : (an <= acap)) (PreH6 : (bn <= bcap)) (PreH7 : (same_sign n_new asize )) (PreH8 : (same_sign m_new bsize )) (PreH9 : (same_sign l rsize )) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (rcap >= 0)) (PreH12 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH13 : (r__mp_d = rp)) (PreH14 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH15 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (m_new)) bn )
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
|--
  “ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m_new)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n_new)) an ) ”
  &&  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  “ (an >= bn) ”
  &&  “ (an = (Zabs (asize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (an <= acap) ”
  &&  “ (bn <= bcap) ”
  &&  “ (same_sign n_new asize ) ”
  &&  “ (same_sign m_new bsize ) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (m_new)) bn )
  **  (UIntArray.undef_full rp an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
.

Definition mpz_abs_add_partial_solve_wit_8 := mpz_abs_add_partial_solve_wit_8_pure -> mpz_abs_add_partial_solve_wit_8_aux.

Definition mpz_abs_add_partial_solve_wit_9 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (n_new: Z) (m_new: Z) (aptr: Z) (bptr: Z) (asize: Z) (bsize: Z) (acap: Z) (bcap: Z) (rsize: Z) (rcap: Z) (b_2: Z) (a_2: Z) (an: Z) (bn: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out + (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n_new)) + (Zabs (m_new)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m_new)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n_new)) an )) (PreH4 : ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) )) (PreH5 : (an >= bn)) (PreH6 : (an = (Zabs (asize)))) (PreH7 : (bn = (Zabs (bsize)))) (PreH8 : (an <= acap)) (PreH9 : (bn <= bcap)) (PreH10 : (same_sign n_new asize )) (PreH11 : (same_sign m_new bsize )) (PreH12 : (same_sign l rsize )) (PreH13 : ((Zabs (rsize)) <= rcap)) (PreH14 : (rcap >= 0)) (PreH15 : (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))) (PreH16 : (r__mp_d = rp)) (PreH17 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH18 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
|--
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n_new)) + (Zabs (m_new)) )) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m_new)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n_new)) an ) ”
  &&  “ ((@Permutation (Z * Z)) ((@cons (Z * Z)) ((Prod2 (a_2) (n_new))) (((@cons (Z * Z)) ((Prod2 (b_2) (m_new))) ((@nil (Z * Z)))))) ((@cons (Z * Z)) ((Prod2 (a) (n))) (((@cons (Z * Z)) ((Prod2 (b) (m))) ((@nil (Z * Z)))))) ) ”
  &&  “ (an >= bn) ”
  &&  “ (an = (Zabs (asize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (an <= acap) ”
  &&  “ (bn <= bcap) ”
  &&  “ (same_sign n_new asize ) ”
  &&  “ (same_sign m_new bsize ) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  (((rp + (an * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (an + 1 ) (Z.max ((Z.max ((an + 1 )) (1))) (rcap)) )
  **  (mpd_store_Z UINT_MOD aptr (Zabs (n_new)) an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (m_new)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg aptr an acap )
  **  (UIntArray.undef_seg bptr bn bcap )
.

(*----- Function mpz_abs_sub -----*)

Definition mpz_abs_sub_safety_wit_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (n)) < (Zabs (m)))) (PreH2 : (retval_3 = (-1))) (PreH3 : (retval_2 = (Zabs (size_2)))) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (n)) = (Zabs (m)))) (PreH2 : (retval_3 = 0)) (PreH3 : (retval_2 = (Zabs (size_2)))) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (n)) > (Zabs (m)))) (PreH2 : (retval_3 = 1)) (PreH3 : (retval_2 = (Zabs (size_2)))) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_4 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (n)) < (Zabs (m)))) (PreH3 : (retval_3 = (-1))) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_5 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (n)) = (Zabs (m)))) (PreH3 : (retval_3 = 0)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_6 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (retval_3 = 1)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_7 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (n)) < (Zabs (m)))) (PreH3 : (retval_3 = (-1))) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_8 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (n)) = (Zabs (m)))) (PreH3 : (retval_3 = 0)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_9 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (retval_3 = (-1))) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_10 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_11 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= bn)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH6 : (cmp < 0)) (PreH7 : (cmp <= 0)) (PreH8 : ((Zabs (n)) < (Zabs (m)))) (PreH9 : (cmp = (-1))) (PreH10 : (bn = (Zabs (b__mp_size)))) (PreH11 : (same_sign m b__mp_size )) (PreH12 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH13 : (an = (Zabs (a__mp_size)))) (PreH14 : (same_sign n a__mp_size )) (PreH15 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH16 : (same_sign l rsize )) (PreH17 : ((Zabs (rsize)) <= rcap)) (PreH18 : (rcap >= 0)) (PreH19 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH20 : (r__mp_d = rp)) (PreH21 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH22 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (retval_2 <> (INT_MIN)) ”
.

Definition mpz_abs_sub_safety_wit_12 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_entail_wit_1 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (retval_3 = 1)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  EX (rptr: Z)  (rsize: Z)  (rcap: Z)  (b__mp_size: Z)  (b__mp_alloc: Z)  (a__mp_size: Z)  (a__mp_alloc: Z)  (a__mp_d: Z)  (b__mp_d: Z) ,
  “ (retval_3 > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (retval_2 = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (retval = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) retval )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) retval_2 )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (retval_3 = 1)) (PreH6 : (retval_2 = (Zabs (size_2)))) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (retval = (Zabs (size)))) (PreH10 : (same_sign n size )) (PreH11 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (cap_3 >= 0) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (retval_3 = 1)) (PreH6 : (retval_2 = (Zabs (size_2)))) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (retval = (Zabs (size)))) (PreH10 : (same_sign n size )) (PreH11 : ((Zabs (size)) <= cap)),
  (cap_3 >= 0)
.

Definition mpz_abs_sub_entail_wit_2 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (an) (rcap)))) (PreH3 : (cmp > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (cmp = 1)) (PreH6 : (bn = (Zabs (b__mp_size)))) (PreH7 : (same_sign m b__mp_size )) (PreH8 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH9 : (an = (Zabs (a__mp_size)))) (PreH10 : (same_sign n a__mp_size )) (PreH11 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (same_sign l rsize )) (PreH14 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (an) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
|--
  EX (rsize_2: Z)  (rcap_2: Z)  (b__mp_size_2: Z)  (b__mp_alloc_2: Z)  (a__mp_size_2: Z)  (a__mp_alloc_2: Z)  (r__mp_alloc: Z)  (r__mp_d: Z)  (a__mp_d_2: Z)  (b__mp_d_2: Z) ,
  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size_2))) ”
  &&  “ (same_sign m b__mp_size_2 ) ”
  &&  “ ((Zabs (b__mp_size_2)) <= b__mp_alloc_2) ”
  &&  “ (an = (Zabs (a__mp_size_2))) ”
  &&  “ (same_sign n a__mp_size_2 ) ”
  &&  “ ((Zabs (a__mp_size_2)) <= a__mp_alloc_2) ”
  &&  “ (same_sign l rsize_2 ) ”
  &&  “ ((Zabs (rsize_2)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap_2))) ”
  &&  “ (r__mp_d = retval) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize_2)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d_2 (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d_2 (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d_2 (Zabs (b__mp_size_2)) b__mp_alloc_2 )
  **  (UIntArray.undef_seg a__mp_d_2 (Zabs (a__mp_size_2)) a__mp_alloc_2 )
  **  (UIntArray.undef_full retval an )
  **  (UIntArray.undef_seg retval an (Z.max ((Z.max (an) (1))) (rcap_2)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (an) (rcap)))) (PreH3 : (cmp > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (cmp = 1)) (PreH6 : (bn = (Zabs (b__mp_size)))) (PreH7 : (same_sign m b__mp_size )) (PreH8 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH9 : (an = (Zabs (a__mp_size)))) (PreH10 : (same_sign n a__mp_size )) (PreH11 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (same_sign l rsize )) (PreH14 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (an) (rcap)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
|--
  EX (rcap_2: Z) ,
  “ (z__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap_2))) ”
  &&  “ (z__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap_2))) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_full retval an )
  **  (UIntArray.undef_seg retval an (Z.max ((Z.max (an) (1))) (rcap_2)) )
).

Definition mpz_abs_sub_entail_wit_3 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (retval_3 = (-1))) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  EX (rptr: Z)  (rsize: Z)  (rcap: Z)  (b__mp_size: Z)  (b__mp_alloc: Z)  (a__mp_size: Z)  (a__mp_alloc: Z)  (a__mp_d: Z)  (b__mp_d: Z) ,
  “ (retval_3 < 0) ”
  &&  “ (retval_3 <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (retval_3 = (-1)) ”
  &&  “ (retval_2 = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (retval = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) retval )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) retval_2 )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 < 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (retval_3 = (-1))) (PreH7 : (retval_2 = (Zabs (size_2)))) (PreH8 : (same_sign m size_2 )) (PreH9 : ((Zabs (size_2)) <= cap_2)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (same_sign n size )) (PreH12 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (cap_3 >= 0) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 < 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (retval_3 = (-1))) (PreH7 : (retval_2 = (Zabs (size_2)))) (PreH8 : (same_sign m size_2 )) (PreH9 : ((Zabs (size_2)) <= cap_2)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (same_sign n size )) (PreH12 : ((Zabs (size)) <= cap)),
  (cap_3 >= 0)
.

Definition mpz_abs_sub_entail_wit_4 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (bn) (rcap)))) (PreH3 : (cmp < 0)) (PreH4 : (cmp <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (cmp = (-1))) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : ((Zabs (rsize)) <= rcap)) (PreH14 : (same_sign l rsize )) (PreH15 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (bn) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
|--
  EX (rsize_2: Z)  (rcap_2: Z)  (b__mp_size_2: Z)  (b__mp_alloc_2: Z)  (a__mp_size_2: Z)  (a__mp_alloc_2: Z)  (r__mp_alloc: Z)  (r__mp_d: Z)  (a__mp_d_2: Z)  (b__mp_d_2: Z) ,
  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size_2))) ”
  &&  “ (same_sign m b__mp_size_2 ) ”
  &&  “ ((Zabs (b__mp_size_2)) <= b__mp_alloc_2) ”
  &&  “ (an = (Zabs (a__mp_size_2))) ”
  &&  “ (same_sign n a__mp_size_2 ) ”
  &&  “ ((Zabs (a__mp_size_2)) <= a__mp_alloc_2) ”
  &&  “ (same_sign l rsize_2 ) ”
  &&  “ ((Zabs (rsize_2)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap_2))) ”
  &&  “ (r__mp_d = retval) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize_2)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap_2))) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d_2 (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d_2 (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d_2 (Zabs (b__mp_size_2)) b__mp_alloc_2 )
  **  (UIntArray.undef_seg a__mp_d_2 (Zabs (a__mp_size_2)) a__mp_alloc_2 )
  **  (UIntArray.undef_full retval bn )
  **  (UIntArray.undef_seg retval bn (Z.max ((Z.max (bn) (1))) (rcap_2)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (bn) (rcap)))) (PreH3 : (cmp < 0)) (PreH4 : (cmp <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (cmp = (-1))) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : ((Zabs (rsize)) <= rcap)) (PreH14 : (same_sign l rsize )) (PreH15 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (bn) (rcap)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
|--
  EX (rcap_2: Z) ,
  “ (z__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap_2))) ”
  &&  “ (z__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap_2))) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap_2))) ”
  &&  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_full retval bn )
  **  (UIntArray.undef_seg retval bn (Z.max ((Z.max (bn) (1))) (rcap_2)) )
).

Definition mpz_abs_sub_return_wit_1 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) 0 )
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  (store_Z r l )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) 0 )
).

Definition mpz_abs_sub_return_wit_1_split_goal_spatial :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  (store_Z r l )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) 0 )
.

Definition mpz_abs_sub_return_wit_2 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= bn)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH6 : (cmp < 0)) (PreH7 : (cmp <= 0)) (PreH8 : ((Zabs (n)) < (Zabs (m)))) (PreH9 : (cmp = (-1))) (PreH10 : (bn = (Zabs (b__mp_size)))) (PreH11 : (same_sign m b__mp_size )) (PreH12 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH13 : (an = (Zabs (a__mp_size)))) (PreH14 : (same_sign n a__mp_size )) (PreH15 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH16 : (same_sign l rsize )) (PreH17 : ((Zabs (rsize)) <= rcap)) (PreH18 : (rcap >= 0)) (PreH19 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH20 : (r__mp_d = rp)) (PreH21 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH22 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) (-retval_2) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= bn)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp < 0)) (PreH11 : (cmp <= 0)) (PreH12 : ((Zabs (n)) < (Zabs (m)))) (PreH13 : (cmp = (-1))) (PreH14 : (bn = (Zabs (b__mp_size)))) (PreH15 : (same_sign m b__mp_size )) (PreH16 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH17 : (an = (Zabs (a__mp_size)))) (PreH18 : (same_sign n a__mp_size )) (PreH19 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH20 : (same_sign l rsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (rcap >= 0)) (PreH23 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH24 : (r__mp_d = rp)) (PreH25 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH26 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) (-retval_2) )
).

Definition mpz_abs_sub_return_wit_2_split_goal_spatial :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= bn)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp < 0)) (PreH11 : (cmp <= 0)) (PreH12 : ((Zabs (n)) < (Zabs (m)))) (PreH13 : (cmp = (-1))) (PreH14 : (bn = (Zabs (b__mp_size)))) (PreH15 : (same_sign m b__mp_size )) (PreH16 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH17 : (an = (Zabs (a__mp_size)))) (PreH18 : (same_sign n a__mp_size )) (PreH19 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH20 : (same_sign l rsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (rcap >= 0)) (PreH23 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH24 : (r__mp_d = rp)) (PreH25 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH26 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) (-retval_2) )
.

Definition mpz_abs_sub_return_wit_3 :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= an)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH6 : (cmp > 0)) (PreH7 : ((Zabs (n)) > (Zabs (m)))) (PreH8 : (cmp = 1)) (PreH9 : (bn = (Zabs (b__mp_size)))) (PreH10 : (same_sign m b__mp_size )) (PreH11 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH12 : (an = (Zabs (a__mp_size)))) (PreH13 : (same_sign n a__mp_size )) (PreH14 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH15 : (same_sign l rsize )) (PreH16 : ((Zabs (rsize)) <= rcap)) (PreH17 : (rcap >= 0)) (PreH18 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH19 : (r__mp_d = rp)) (PreH20 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH21 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval_2 )
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= an)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp > 0)) (PreH11 : ((Zabs (n)) > (Zabs (m)))) (PreH12 : (cmp = 1)) (PreH13 : (bn = (Zabs (b__mp_size)))) (PreH14 : (same_sign m b__mp_size )) (PreH15 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH16 : (an = (Zabs (a__mp_size)))) (PreH17 : (same_sign n a__mp_size )) (PreH18 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH19 : (same_sign l rsize )) (PreH20 : ((Zabs (rsize)) <= rcap)) (PreH21 : (rcap >= 0)) (PreH22 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH23 : (r__mp_d = rp)) (PreH24 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH25 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval_2 )
).

Definition mpz_abs_sub_return_wit_3_split_goal_spatial :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= an)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp > 0)) (PreH11 : ((Zabs (n)) > (Zabs (m)))) (PreH12 : (cmp = 1)) (PreH13 : (bn = (Zabs (b__mp_size)))) (PreH14 : (same_sign m b__mp_size )) (PreH15 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH16 : (an = (Zabs (a__mp_size)))) (PreH17 : (same_sign n a__mp_size )) (PreH18 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH19 : (same_sign l rsize )) (PreH20 : ((Zabs (rsize)) <= rcap)) (PreH21 : (rcap >= 0)) (PreH22 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH23 : (r__mp_d = rp)) (PreH24 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH25 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval_2 )
.

Definition mpz_abs_sub_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) ,
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_abs_sub_partial_solve_wit_2_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_abs_sub_partial_solve_wit_2_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_abs_sub_partial_solve_wit_2_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_abs_sub_partial_solve_wit_2 := mpz_abs_sub_partial_solve_wit_2_pure -> mpz_abs_sub_partial_solve_wit_2_aux.

Definition mpz_abs_sub_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (same_sign n size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_sub_partial_solve_wit_4_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (size_2 <= INT_MAX) ”
  &&  “ (INT_MIN < size_2) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap_2 <= INT_MAX)) (PreH5 : (size_2 <= INT_MAX)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap >= INT_MIN)) (PreH8 : (size >= INT_MIN)) (PreH9 : (cap_2 >= INT_MIN)) (PreH10 : (size_2 >= INT_MIN)) (PreH11 : (same_sign m size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign n size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
).

Definition mpz_abs_sub_partial_solve_wit_4_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap_2 <= INT_MAX)) (PreH5 : (size_2 <= INT_MAX)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap >= INT_MIN)) (PreH8 : (size >= INT_MIN)) (PreH9 : (cap_2 >= INT_MIN)) (PreH10 : (size_2 >= INT_MIN)) (PreH11 : (same_sign m size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign n size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
.

Definition mpz_abs_sub_partial_solve_wit_4_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
  &&  “ (size_2 <= INT_MAX) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_sub_partial_solve_wit_4 := mpz_abs_sub_partial_solve_wit_4_pure -> mpz_abs_sub_partial_solve_wit_4_aux.

Definition mpz_abs_sub_partial_solve_wit_5_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zabs (size_2)))) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval_2 >= 0) ”
  &&  “ (retval >= 0) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (size_2 <= INT_MAX)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (cap >= INT_MIN)) (PreH9 : (size >= INT_MIN)) (PreH10 : (retval_2 >= INT_MIN)) (PreH11 : (cap_2 >= INT_MIN)) (PreH12 : (size_2 >= INT_MIN)) (PreH13 : (retval_2 = (Zabs (size_2)))) (PreH14 : (same_sign m size_2 )) (PreH15 : ((Zabs (size_2)) <= cap_2)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (same_sign n size )) (PreH18 : ((Zabs (size)) <= cap)),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval >= 0) ”
  &&  “ (retval_2 >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_5_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (size_2 <= INT_MAX)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (cap >= INT_MIN)) (PreH9 : (size >= INT_MIN)) (PreH10 : (retval_2 >= INT_MIN)) (PreH11 : (cap_2 >= INT_MIN)) (PreH12 : (size_2 >= INT_MIN)) (PreH13 : (retval_2 = (Zabs (size_2)))) (PreH14 : (same_sign m size_2 )) (PreH15 : ((Zabs (size_2)) <= cap_2)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (same_sign n size )) (PreH18 : ((Zabs (size)) <= cap)),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_5_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (size_2 <= INT_MAX)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (cap >= INT_MIN)) (PreH9 : (size >= INT_MIN)) (PreH10 : (retval_2 >= INT_MIN)) (PreH11 : (cap_2 >= INT_MIN)) (PreH12 : (size_2 >= INT_MIN)) (PreH13 : (retval_2 = (Zabs (size_2)))) (PreH14 : (same_sign m size_2 )) (PreH15 : ((Zabs (size_2)) <= cap_2)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (same_sign n size )) (PreH18 : ((Zabs (size)) <= cap)),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval_2 >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_5_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zabs (size_2)))) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ (retval >= 0) ”
  &&  “ (retval_2 >= 0) ”
  &&  “ (retval_2 = (Zabs (size_2))) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_sub_partial_solve_wit_5 := mpz_abs_sub_partial_solve_wit_5_pure -> mpz_abs_sub_partial_solve_wit_5_aux.

Definition mpz_abs_sub_partial_solve_wit_6_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (same_sign l rsize )) (PreH12 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (an <= INT_MAX) ”
  &&  “ (an >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : ((Zabs (rsize)) <= rcap)) (PreH29 : (same_sign l rsize )) (PreH30 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (an >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_6_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : ((Zabs (rsize)) <= rcap)) (PreH29 : (same_sign l rsize )) (PreH30 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (an >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_6_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (same_sign l rsize )) (PreH12 : (rcap >= 0)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (an >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
.

Definition mpz_abs_sub_partial_solve_wit_6 := mpz_abs_sub_partial_solve_wit_6_pure -> mpz_abs_sub_partial_solve_wit_6_aux.

Definition mpz_abs_sub_partial_solve_wit_7_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : (same_sign l rsize )) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (rcap >= 0)) (PreH13 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH14 : (r__mp_d = rp)) (PreH15 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH16 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (bn >= 0) ”
  &&  “ (an > 0) ”
  &&  “ (an >= bn) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_7_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an >= bn) ”
.

Definition mpz_abs_sub_partial_solve_wit_7_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an > 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_7_pure_split_goal_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (bn >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_7_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : (same_sign l rsize )) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (rcap >= 0)) (PreH13 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH14 : (r__mp_d = rp)) (PreH15 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH16 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_full rp an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_7 := mpz_abs_sub_partial_solve_wit_7_pure -> mpz_abs_sub_partial_solve_wit_7_aux.

Definition mpz_abs_sub_partial_solve_wit_8_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp > 0)) (PreH5 : ((Zabs (n)) > (Zabs (m)))) (PreH6 : (cmp = 1)) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : (same_sign l rsize )) (PreH14 : ((Zabs (rsize)) <= rcap)) (PreH15 : (rcap >= 0)) (PreH16 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH17 : (r__mp_d = rp)) (PreH18 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH19 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp > 0)) (PreH23 : ((Zabs (n)) > (Zabs (m)))) (PreH24 : (cmp = 1)) (PreH25 : (bn = (Zabs (b__mp_size)))) (PreH26 : (same_sign m b__mp_size )) (PreH27 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH28 : (an = (Zabs (a__mp_size)))) (PreH29 : (same_sign n a__mp_size )) (PreH30 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH31 : (same_sign l rsize )) (PreH32 : ((Zabs (rsize)) <= rcap)) (PreH33 : (rcap >= 0)) (PreH34 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH35 : (r__mp_d = rp)) (PreH36 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH37 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
).

Definition mpz_abs_sub_partial_solve_wit_8_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp > 0)) (PreH23 : ((Zabs (n)) > (Zabs (m)))) (PreH24 : (cmp = 1)) (PreH25 : (bn = (Zabs (b__mp_size)))) (PreH26 : (same_sign m b__mp_size )) (PreH27 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH28 : (an = (Zabs (a__mp_size)))) (PreH29 : (same_sign n a__mp_size )) (PreH30 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH31 : (same_sign l rsize )) (PreH32 : ((Zabs (rsize)) <= rcap)) (PreH33 : (rcap >= 0)) (PreH34 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH35 : (r__mp_d = rp)) (PreH36 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH37 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
.

Definition mpz_abs_sub_partial_solve_wit_8_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp > 0)) (PreH5 : ((Zabs (n)) > (Zabs (m)))) (PreH6 : (cmp = 1)) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : (same_sign l rsize )) (PreH14 : ((Zabs (rsize)) <= rcap)) (PreH15 : (rcap >= 0)) (PreH16 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH17 : (r__mp_d = rp)) (PreH18 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH19 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) )) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_8 := mpz_abs_sub_partial_solve_wit_8_pure -> mpz_abs_sub_partial_solve_wit_8_aux.

Definition mpz_abs_sub_partial_solve_wit_9_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (same_sign l rsize )) (PreH13 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (bn <= INT_MAX) ”
  &&  “ (bn >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (same_sign l rsize )) (PreH31 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (bn >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_9_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (same_sign l rsize )) (PreH31 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (bn >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_9_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (same_sign l rsize )) (PreH13 : (rcap >= 0)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (bn >= 0) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
.

Definition mpz_abs_sub_partial_solve_wit_9 := mpz_abs_sub_partial_solve_wit_9_pure -> mpz_abs_sub_partial_solve_wit_9_aux.

Definition mpz_abs_sub_partial_solve_wit_10_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : (same_sign l rsize )) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (rcap >= 0)) (PreH14 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH15 : (r__mp_d = rp)) (PreH16 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH17 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (an >= 0) ”
  &&  “ (bn > 0) ”
  &&  “ (bn >= an) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn >= an) ”
  &&  “ (bn > 0) ”
  &&  “ (an >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_10_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn >= an) ”
.

Definition mpz_abs_sub_partial_solve_wit_10_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn > 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_10_pure_split_goal_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (an >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_10_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : (same_sign l rsize )) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (rcap >= 0)) (PreH14 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH15 : (r__mp_d = rp)) (PreH16 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH17 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn >= an) ”
  &&  “ (bn > 0) ”
  &&  “ (an >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (UIntArray.undef_full rp bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_10 := mpz_abs_sub_partial_solve_wit_10_pure -> mpz_abs_sub_partial_solve_wit_10_aux.

Definition mpz_abs_sub_partial_solve_wit_11_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp < 0)) (PreH5 : (cmp <= 0)) (PreH6 : ((Zabs (n)) < (Zabs (m)))) (PreH7 : (cmp = (-1))) (PreH8 : (bn = (Zabs (b__mp_size)))) (PreH9 : (same_sign m b__mp_size )) (PreH10 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH11 : (an = (Zabs (a__mp_size)))) (PreH12 : (same_sign n a__mp_size )) (PreH13 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH14 : (same_sign l rsize )) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (rcap >= 0)) (PreH17 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH18 : (r__mp_d = rp)) (PreH19 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH20 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp < 0)) (PreH23 : (cmp <= 0)) (PreH24 : ((Zabs (n)) < (Zabs (m)))) (PreH25 : (cmp = (-1))) (PreH26 : (bn = (Zabs (b__mp_size)))) (PreH27 : (same_sign m b__mp_size )) (PreH28 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH29 : (an = (Zabs (a__mp_size)))) (PreH30 : (same_sign n a__mp_size )) (PreH31 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH32 : (same_sign l rsize )) (PreH33 : ((Zabs (rsize)) <= rcap)) (PreH34 : (rcap >= 0)) (PreH35 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH36 : (r__mp_d = rp)) (PreH37 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH38 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
).

Definition mpz_abs_sub_partial_solve_wit_11_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp < 0)) (PreH23 : (cmp <= 0)) (PreH24 : ((Zabs (n)) < (Zabs (m)))) (PreH25 : (cmp = (-1))) (PreH26 : (bn = (Zabs (b__mp_size)))) (PreH27 : (same_sign m b__mp_size )) (PreH28 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH29 : (an = (Zabs (a__mp_size)))) (PreH30 : (same_sign n a__mp_size )) (PreH31 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH32 : (same_sign l rsize )) (PreH33 : ((Zabs (rsize)) <= rcap)) (PreH34 : (rcap >= 0)) (PreH35 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH36 : (r__mp_d = rp)) (PreH37 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH38 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
.

Definition mpz_abs_sub_partial_solve_wit_11_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp < 0)) (PreH5 : (cmp <= 0)) (PreH6 : ((Zabs (n)) < (Zabs (m)))) (PreH7 : (cmp = (-1))) (PreH8 : (bn = (Zabs (b__mp_size)))) (PreH9 : (same_sign m b__mp_size )) (PreH10 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH11 : (an = (Zabs (a__mp_size)))) (PreH12 : (same_sign n a__mp_size )) (PreH13 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH14 : (same_sign l rsize )) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (rcap >= 0)) (PreH17 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH18 : (r__mp_d = rp)) (PreH19 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH20 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) )) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_11 := mpz_abs_sub_partial_solve_wit_11_pure -> mpz_abs_sub_partial_solve_wit_11_aux.

(*----- Function mpz_add -----*)

Definition mpz_add_safety_wit_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_add_safety_wit_2 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign n size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) >= 0)) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_add_safety_wit_3 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
).

Definition mpz_add_safety_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
.

Definition mpz_add_safety_wit_4 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign n size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) < 0)) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_add_safety_wit_5 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
).

Definition mpz_add_safety_wit_5_split_goal_1 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
.

Definition mpz_add_return_wit_1 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> retval)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n + m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n + m ) retval ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_add_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n + m ) retval ) ”
.

Definition mpz_add_return_wit_1_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_add_return_wit_2 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-retval))
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n + m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
  &&  “ (same_sign (n + m ) (-retval) ) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_add_return_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
.

Definition mpz_add_return_wit_2_split_goal_2 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n + m ) (-retval) ) ”
.

Definition mpz_add_return_wit_2_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_add_return_wit_3 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> retval)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n + m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n + m ) retval ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_add_return_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n + m ) retval ) ”
.

Definition mpz_add_return_wit_3_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_add_return_wit_4 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-retval))
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n + m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
  &&  “ (same_sign (n + m ) (-retval) ) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_add_return_wit_4_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
.

Definition mpz_add_return_wit_4_split_goal_2 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n + m ) (-retval) ) ”
.

Definition mpz_add_return_wit_4_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n + m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_add_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) ,
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_add_partial_solve_wit_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_add_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_add_partial_solve_wit_4 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_add_partial_solve_wit_5 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
.

Definition mpz_add_partial_solve_wit_6 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 >= 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) + (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 >= 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_add_partial_solve_wit_7 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) + (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 < 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_add_partial_solve_wit_8 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
.

Definition mpz_add_partial_solve_wit_9 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 >= 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) - (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 >= 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_add_partial_solve_wit_10 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) - (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 < 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

(*----- Function mpz_sub -----*)

Definition mpz_sub_safety_wit_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_2 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign n size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) >= 0)) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_3 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
).

Definition mpz_sub_safety_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
.

Definition mpz_sub_safety_wit_4 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign n size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) < 0)) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_5 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
).

Definition mpz_sub_safety_wit_5_split_goal_1 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
.

Definition mpz_sub_return_wit_1 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> retval)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
.

Definition mpz_sub_return_wit_1_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_return_wit_2 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-retval))
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
  &&  “ (same_sign (n - m ) (-retval) ) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
.

Definition mpz_sub_return_wit_2_split_goal_2 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) (-retval) ) ”
.

Definition mpz_sub_return_wit_2_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_return_wit_3 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> retval)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
.

Definition mpz_sub_return_wit_3_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_return_wit_4 :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-retval))
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
  &&  “ (same_sign (n - m ) (-retval) ) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_4_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
.

Definition mpz_sub_return_wit_4_split_goal_2 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) (-retval) ) ”
.

Definition mpz_sub_return_wit_4_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) ,
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_4 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_5 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
.

Definition mpz_sub_partial_solve_wit_6 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 >= 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) - (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 >= 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_7 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) - (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 < 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_8 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
.

Definition mpz_sub_partial_solve_wit_9 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 >= 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) + (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 >= 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_10 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) + (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 < 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpn_sub_implementation_entail_default :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) ,
  (“ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an ))
|--
EX (val_a_2: Z) (val_b_2: Z) ,
  (“ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_2 an )
  **  (mpd_store_Z UINT_MOD bp val_b_2 bn )
  **  (UIntArray.undef_full rp an ))
  **
  (ALL (retval: Z),
  (EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a_2 - val_b_2 )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_2 an )
  **  (mpd_store_Z UINT_MOD bp val_b_2 bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out_2 an ))
  -*
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
.

Definition mpn_sub_n_implementation_entail_default :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) ,
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n ))
|--
EX (val_a_2: Z) (val_b_2: Z) ,
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_2 n )
  **  (mpd_store_Z UINT_MOD bp val_b_2 n )
  **  (UIntArray.undef_full rp n ))
  **
  (ALL (retval: Z),
  (EX (val_r_2: Z) ,
  “ ((val_r_2 - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a_2 - val_b_2 )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_2 n )
  **  (mpd_store_Z UINT_MOD bp val_b_2 n )
  **  (mpd_store_Z UINT_MOD rp val_r_2 n ))
  -*
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r n )))
.

Definition mpn_add_n_implementation_entail_default :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (bp: Z) (n: Z) ,
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n ))
|--
EX (val_a_2: Z) (val_b_2: Z) ,
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_2 n )
  **  (mpd_store_Z UINT_MOD bp val_b_2 n )
  **  (UIntArray.undef_full rp n ))
  **
  (ALL (retval: Z),
  (EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a_2 + val_b_2 )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_2 n )
  **  (mpd_store_Z UINT_MOD bp val_b_2 n )
  **  (mpd_store_Z UINT_MOD rp val_r_out_2 n ))
  -*
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )))
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.

Axiom proof_of_gmp_abs_safety_wit_1 : gmp_abs_safety_wit_1.
Axiom proof_of_gmp_abs_safety_wit_2 : gmp_abs_safety_wit_2.
Axiom proof_of_gmp_abs_return_wit_1 : gmp_abs_return_wit_1.
Axiom proof_of_gmp_abs_return_wit_2 : gmp_abs_return_wit_2.
Axiom proof_of_gmp_max_return_wit_1 : gmp_max_return_wit_1.
Axiom proof_of_gmp_max_return_wit_2 : gmp_max_return_wit_2.
Axiom proof_of_gmp_cmp_safety_wit_1 : gmp_cmp_safety_wit_1.
Axiom proof_of_gmp_cmp_safety_wit_2 : gmp_cmp_safety_wit_2.
Axiom proof_of_gmp_cmp_safety_wit_3 : gmp_cmp_safety_wit_3.
Axiom proof_of_gmp_cmp_safety_wit_4 : gmp_cmp_safety_wit_4.
Axiom proof_of_gmp_cmp_return_wit_1 : gmp_cmp_return_wit_1.
Axiom proof_of_gmp_cmp_return_wit_2 : gmp_cmp_return_wit_2.
Axiom proof_of_gmp_cmp_return_wit_3 : gmp_cmp_return_wit_3.
Axiom proof_of_mpn_copyi_safety_wit_1 : mpn_copyi_safety_wit_1.
Axiom proof_of_mpn_copyi_safety_wit_2 : mpn_copyi_safety_wit_2.
Axiom proof_of_mpn_copyi_safety_wit_3 : mpn_copyi_safety_wit_3.
Axiom proof_of_mpn_copyi_entail_wit_1 : mpn_copyi_entail_wit_1.
Axiom proof_of_mpn_copyi_entail_wit_2 : mpn_copyi_entail_wit_2.
Axiom proof_of_mpn_copyi_return_wit_1 : mpn_copyi_return_wit_1.
Axiom proof_of_mpn_copyi_partial_solve_wit_1 : mpn_copyi_partial_solve_wit_1.
Axiom proof_of_mpn_copyi_partial_solve_wit_2 : mpn_copyi_partial_solve_wit_2.
Axiom proof_of_mpn_copyi_partial_solve_wit_3 : mpn_copyi_partial_solve_wit_3.
Axiom proof_of_mpn_copyi_which_implies_wit_1 : mpn_copyi_which_implies_wit_1.
Axiom proof_of_mpn_cmp_safety_wit_1 : mpn_cmp_safety_wit_1.
Axiom proof_of_mpn_cmp_safety_wit_2 : mpn_cmp_safety_wit_2.
Axiom proof_of_mpn_cmp_safety_wit_3 : mpn_cmp_safety_wit_3.
Axiom proof_of_mpn_cmp_safety_wit_4 : mpn_cmp_safety_wit_4.
Axiom proof_of_mpn_cmp_safety_wit_5 : mpn_cmp_safety_wit_5.
Axiom proof_of_mpn_cmp_safety_wit_6 : mpn_cmp_safety_wit_6.
Axiom proof_of_mpn_cmp_safety_wit_7 : mpn_cmp_safety_wit_7.
Axiom proof_of_mpn_cmp_safety_wit_8 : mpn_cmp_safety_wit_8.
Axiom proof_of_mpn_cmp_safety_wit_9 : mpn_cmp_safety_wit_9.
Axiom proof_of_mpn_cmp_entail_wit_1 : mpn_cmp_entail_wit_1.
Axiom proof_of_mpn_cmp_entail_wit_2 : mpn_cmp_entail_wit_2.
Axiom proof_of_mpn_cmp_return_wit_1 : mpn_cmp_return_wit_1.
Axiom proof_of_mpn_cmp_return_wit_2 : mpn_cmp_return_wit_2.
Axiom proof_of_mpn_cmp_return_wit_3 : mpn_cmp_return_wit_3.
Axiom proof_of_mpn_cmp_partial_solve_wit_1 : mpn_cmp_partial_solve_wit_1.
Axiom proof_of_mpn_cmp_partial_solve_wit_2 : mpn_cmp_partial_solve_wit_2.
Axiom proof_of_mpn_cmp_partial_solve_wit_3 : mpn_cmp_partial_solve_wit_3.
Axiom proof_of_mpn_cmp_partial_solve_wit_4 : mpn_cmp_partial_solve_wit_4.
Axiom proof_of_mpn_cmp_partial_solve_wit_5 : mpn_cmp_partial_solve_wit_5.
Axiom proof_of_mpn_cmp_which_implies_wit_1 : mpn_cmp_which_implies_wit_1.
Axiom proof_of_mpn_cmp4_safety_wit_1 : mpn_cmp4_safety_wit_1.
Axiom proof_of_mpn_cmp4_safety_wit_2 : mpn_cmp4_safety_wit_2.
Axiom proof_of_mpn_cmp4_safety_wit_3 : mpn_cmp4_safety_wit_3.
Axiom proof_of_mpn_cmp4_return_wit_1 : mpn_cmp4_return_wit_1.
Axiom proof_of_mpn_cmp4_return_wit_2 : mpn_cmp4_return_wit_2.
Axiom proof_of_mpn_cmp4_return_wit_3 : mpn_cmp4_return_wit_3.
Axiom proof_of_mpn_cmp4_return_wit_4 : mpn_cmp4_return_wit_4.
Axiom proof_of_mpn_cmp4_return_wit_5 : mpn_cmp4_return_wit_5.
Axiom proof_of_mpn_cmp4_partial_solve_wit_1 : mpn_cmp4_partial_solve_wit_1.
Axiom proof_of_mpn_normalized_size_safety_wit_1 : mpn_normalized_size_safety_wit_1.
Axiom proof_of_mpn_normalized_size_safety_wit_2 : mpn_normalized_size_safety_wit_2.
Axiom proof_of_mpn_normalized_size_safety_wit_3 : mpn_normalized_size_safety_wit_3.
Axiom proof_of_mpn_normalized_size_safety_wit_4 : mpn_normalized_size_safety_wit_4.
Axiom proof_of_mpn_normalized_size_safety_wit_5 : mpn_normalized_size_safety_wit_5.
Axiom proof_of_mpn_normalized_size_safety_wit_6 : mpn_normalized_size_safety_wit_6.
Axiom proof_of_mpn_normalized_size_entail_wit_1 : mpn_normalized_size_entail_wit_1.
Axiom proof_of_mpn_normalized_size_entail_wit_2 : mpn_normalized_size_entail_wit_2.
Axiom proof_of_mpn_normalized_size_entail_wit_3 : mpn_normalized_size_entail_wit_3.
Axiom proof_of_mpn_normalized_size_return_wit_1 : mpn_normalized_size_return_wit_1.
Axiom proof_of_mpn_normalized_size_return_wit_2 : mpn_normalized_size_return_wit_2.
Axiom proof_of_mpn_normalized_size_partial_solve_wit_1 : mpn_normalized_size_partial_solve_wit_1.
Axiom proof_of_mpn_normalized_size_partial_solve_wit_2 : mpn_normalized_size_partial_solve_wit_2.
Axiom proof_of_mpn_normalized_size_which_implies_wit_1 : mpn_normalized_size_which_implies_wit_1.
Axiom proof_of_mpn_add_1_safety_wit_1 : mpn_add_1_safety_wit_1.
Axiom proof_of_mpn_add_1_safety_wit_2 : mpn_add_1_safety_wit_2.
Axiom proof_of_mpn_add_1_safety_wit_3 : mpn_add_1_safety_wit_3.
Axiom proof_of_mpn_add_1_safety_wit_4 : mpn_add_1_safety_wit_4.
Axiom proof_of_mpn_add_1_safety_wit_5 : mpn_add_1_safety_wit_5.
Axiom proof_of_mpn_add_1_safety_wit_6 : mpn_add_1_safety_wit_6.
Axiom proof_of_mpn_add_1_safety_wit_7 : mpn_add_1_safety_wit_7.
Axiom proof_of_mpn_add_1_safety_wit_8 : mpn_add_1_safety_wit_8.
Axiom proof_of_mpn_add_1_safety_wit_9 : mpn_add_1_safety_wit_9.
Axiom proof_of_mpn_add_1_entail_wit_1_1 : mpn_add_1_entail_wit_1_1.
Axiom proof_of_mpn_add_1_entail_wit_1_2 : mpn_add_1_entail_wit_1_2.
Axiom proof_of_mpn_add_1_entail_wit_2_1 : mpn_add_1_entail_wit_2_1.
Axiom proof_of_mpn_add_1_entail_wit_2_2 : mpn_add_1_entail_wit_2_2.
Axiom proof_of_mpn_add_1_return_wit_1 : mpn_add_1_return_wit_1.
Axiom proof_of_mpn_add_1_partial_solve_wit_1 : mpn_add_1_partial_solve_wit_1.
Axiom proof_of_mpn_add_1_partial_solve_wit_2 : mpn_add_1_partial_solve_wit_2.
Axiom proof_of_mpn_add_1_partial_solve_wit_3 : mpn_add_1_partial_solve_wit_3.
Axiom proof_of_mpn_add_1_partial_solve_wit_4 : mpn_add_1_partial_solve_wit_4.
Axiom proof_of_mpn_add_1_partial_solve_wit_5 : mpn_add_1_partial_solve_wit_5.
Axiom proof_of_mpn_add_1_partial_solve_wit_6 : mpn_add_1_partial_solve_wit_6.
Axiom proof_of_mpn_add_1_partial_solve_wit_7 : mpn_add_1_partial_solve_wit_7.
Axiom proof_of_mpn_add_1_which_implies_wit_1 : mpn_add_1_which_implies_wit_1.
Axiom proof_of_mpn_add_n_safety_wit_1 : mpn_add_n_safety_wit_1.
Axiom proof_of_mpn_add_n_safety_wit_2 : mpn_add_n_safety_wit_2.
Axiom proof_of_mpn_add_n_safety_wit_3 : mpn_add_n_safety_wit_3.
Axiom proof_of_mpn_add_n_safety_wit_4 : mpn_add_n_safety_wit_4.
Axiom proof_of_mpn_add_n_safety_wit_5 : mpn_add_n_safety_wit_5.
Axiom proof_of_mpn_add_n_safety_wit_6 : mpn_add_n_safety_wit_6.
Axiom proof_of_mpn_add_n_safety_wit_7 : mpn_add_n_safety_wit_7.
Axiom proof_of_mpn_add_n_safety_wit_8 : mpn_add_n_safety_wit_8.
Axiom proof_of_mpn_add_n_safety_wit_9 : mpn_add_n_safety_wit_9.
Axiom proof_of_mpn_add_n_safety_wit_10 : mpn_add_n_safety_wit_10.
Axiom proof_of_mpn_add_n_entail_wit_1 : mpn_add_n_entail_wit_1.
Axiom proof_of_mpn_add_n_entail_wit_2_1 : mpn_add_n_entail_wit_2_1.
Axiom proof_of_mpn_add_n_entail_wit_2_2 : mpn_add_n_entail_wit_2_2.
Axiom proof_of_mpn_add_n_entail_wit_2_3 : mpn_add_n_entail_wit_2_3.
Axiom proof_of_mpn_add_n_entail_wit_2_4 : mpn_add_n_entail_wit_2_4.
Axiom proof_of_mpn_add_n_return_wit_1 : mpn_add_n_return_wit_1.
Axiom proof_of_mpn_add_n_partial_solve_wit_1 : mpn_add_n_partial_solve_wit_1.
Axiom proof_of_mpn_add_n_partial_solve_wit_2 : mpn_add_n_partial_solve_wit_2.
Axiom proof_of_mpn_add_n_partial_solve_wit_3 : mpn_add_n_partial_solve_wit_3.
Axiom proof_of_mpn_add_n_partial_solve_wit_4 : mpn_add_n_partial_solve_wit_4.
Axiom proof_of_mpn_add_n_partial_solve_wit_5 : mpn_add_n_partial_solve_wit_5.
Axiom proof_of_mpn_add_n_partial_solve_wit_6 : mpn_add_n_partial_solve_wit_6.
Axiom proof_of_mpn_add_n_partial_solve_wit_7 : mpn_add_n_partial_solve_wit_7.
Axiom proof_of_mpn_add_n_which_implies_wit_1 : mpn_add_n_which_implies_wit_1.
Axiom proof_of_mpn_add_safety_wit_1 : mpn_add_safety_wit_1.
Axiom proof_of_mpn_add_entail_wit_1 : mpn_add_entail_wit_1.
Axiom proof_of_mpn_add_return_wit_1 : mpn_add_return_wit_1.
Axiom proof_of_mpn_add_return_wit_2 : mpn_add_return_wit_2.
Axiom proof_of_mpn_add_partial_solve_wit_1 : mpn_add_partial_solve_wit_1.
Axiom proof_of_mpn_add_partial_solve_wit_2 : mpn_add_partial_solve_wit_2.
Axiom proof_of_mpn_add_partial_solve_wit_3 : mpn_add_partial_solve_wit_3.
Axiom proof_of_mpn_add_partial_solve_wit_4 : mpn_add_partial_solve_wit_4.
Axiom proof_of_mpn_add_partial_solve_wit_5 : mpn_add_partial_solve_wit_5.
Axiom proof_of_mpn_add_which_implies_wit_1 : mpn_add_which_implies_wit_1.
Axiom proof_of_mpn_add_which_implies_wit_2 : mpn_add_which_implies_wit_2.
Axiom proof_of_mpn_add_which_implies_wit_3 : mpn_add_which_implies_wit_3.
Axiom proof_of_gmp_umul_ppmm_safety_wit_1 : gmp_umul_ppmm_safety_wit_1.
Axiom proof_of_gmp_umul_ppmm_safety_wit_2 : gmp_umul_ppmm_safety_wit_2.
Axiom proof_of_gmp_umul_ppmm_safety_wit_3 : gmp_umul_ppmm_safety_wit_3.
Axiom proof_of_gmp_umul_ppmm_safety_wit_4 : gmp_umul_ppmm_safety_wit_4.
Axiom proof_of_gmp_umul_ppmm_safety_wit_5 : gmp_umul_ppmm_safety_wit_5.
Axiom proof_of_gmp_umul_ppmm_safety_wit_6 : gmp_umul_ppmm_safety_wit_6.
Axiom proof_of_gmp_umul_ppmm_safety_wit_7 : gmp_umul_ppmm_safety_wit_7.
Axiom proof_of_gmp_umul_ppmm_safety_wit_8 : gmp_umul_ppmm_safety_wit_8.
Axiom proof_of_gmp_umul_ppmm_safety_wit_9 : gmp_umul_ppmm_safety_wit_9.
Axiom proof_of_gmp_umul_ppmm_safety_wit_10 : gmp_umul_ppmm_safety_wit_10.
Axiom proof_of_gmp_umul_ppmm_safety_wit_11 : gmp_umul_ppmm_safety_wit_11.
Axiom proof_of_gmp_umul_ppmm_safety_wit_12 : gmp_umul_ppmm_safety_wit_12.
Axiom proof_of_gmp_umul_ppmm_safety_wit_13 : gmp_umul_ppmm_safety_wit_13.
Axiom proof_of_gmp_umul_ppmm_safety_wit_14 : gmp_umul_ppmm_safety_wit_14.
Axiom proof_of_gmp_umul_ppmm_safety_wit_15 : gmp_umul_ppmm_safety_wit_15.
Axiom proof_of_gmp_umul_ppmm_safety_wit_16 : gmp_umul_ppmm_safety_wit_16.
Axiom proof_of_gmp_umul_ppmm_safety_wit_17 : gmp_umul_ppmm_safety_wit_17.
Axiom proof_of_gmp_umul_ppmm_safety_wit_18 : gmp_umul_ppmm_safety_wit_18.
Axiom proof_of_gmp_umul_ppmm_safety_wit_19 : gmp_umul_ppmm_safety_wit_19.
Axiom proof_of_gmp_umul_ppmm_entail_wit_1 : gmp_umul_ppmm_entail_wit_1.
Axiom proof_of_gmp_umul_ppmm_entail_wit_2 : gmp_umul_ppmm_entail_wit_2.
Axiom proof_of_gmp_umul_ppmm_return_wit_1 : gmp_umul_ppmm_return_wit_1.
Axiom proof_of_gmp_umul_ppmm_return_wit_2 : gmp_umul_ppmm_return_wit_2.
Axiom proof_of_mpn_mul_1_safety_wit_1 : mpn_mul_1_safety_wit_1.
Axiom proof_of_mpn_mul_1_safety_wit_2 : mpn_mul_1_safety_wit_2.
Axiom proof_of_mpn_mul_1_safety_wit_3 : mpn_mul_1_safety_wit_3.
Axiom proof_of_mpn_mul_1_safety_wit_4 : mpn_mul_1_safety_wit_4.
Axiom proof_of_mpn_mul_1_safety_wit_5 : mpn_mul_1_safety_wit_5.
Axiom proof_of_mpn_mul_1_safety_wit_6 : mpn_mul_1_safety_wit_6.
Axiom proof_of_mpn_mul_1_entail_wit_1 : mpn_mul_1_entail_wit_1.
Axiom proof_of_mpn_mul_1_entail_wit_2 : mpn_mul_1_entail_wit_2.
Axiom proof_of_mpn_mul_1_entail_wit_3 : mpn_mul_1_entail_wit_3.
Axiom proof_of_mpn_mul_1_entail_wit_4 : mpn_mul_1_entail_wit_4.
Axiom proof_of_mpn_mul_1_entail_wit_5_1 : mpn_mul_1_entail_wit_5_1.
Axiom proof_of_mpn_mul_1_entail_wit_5_2 : mpn_mul_1_entail_wit_5_2.
Axiom proof_of_mpn_mul_1_return_wit_1 : mpn_mul_1_return_wit_1.
Axiom proof_of_mpn_mul_1_partial_solve_wit_1 : mpn_mul_1_partial_solve_wit_1.
Axiom proof_of_mpn_mul_1_partial_solve_wit_2 : mpn_mul_1_partial_solve_wit_2.
Axiom proof_of_mpn_mul_1_partial_solve_wit_3 : mpn_mul_1_partial_solve_wit_3.
Axiom proof_of_mpn_mul_1_partial_solve_wit_4 : mpn_mul_1_partial_solve_wit_4.
Axiom proof_of_mpn_sub_1_safety_wit_1 : mpn_sub_1_safety_wit_1.
Axiom proof_of_mpn_sub_1_safety_wit_2 : mpn_sub_1_safety_wit_2.
Axiom proof_of_mpn_sub_1_safety_wit_3 : mpn_sub_1_safety_wit_3.
Axiom proof_of_mpn_sub_1_safety_wit_4 : mpn_sub_1_safety_wit_4.
Axiom proof_of_mpn_sub_1_safety_wit_5 : mpn_sub_1_safety_wit_5.
Axiom proof_of_mpn_sub_1_safety_wit_6 : mpn_sub_1_safety_wit_6.
Axiom proof_of_mpn_sub_1_safety_wit_7 : mpn_sub_1_safety_wit_7.
Axiom proof_of_mpn_sub_1_safety_wit_8 : mpn_sub_1_safety_wit_8.
Axiom proof_of_mpn_sub_1_safety_wit_9 : mpn_sub_1_safety_wit_9.
Axiom proof_of_mpn_sub_1_entail_wit_1_1 : mpn_sub_1_entail_wit_1_1.
Axiom proof_of_mpn_sub_1_entail_wit_1_2 : mpn_sub_1_entail_wit_1_2.
Axiom proof_of_mpn_sub_1_entail_wit_2_1 : mpn_sub_1_entail_wit_2_1.
Axiom proof_of_mpn_sub_1_entail_wit_2_2 : mpn_sub_1_entail_wit_2_2.
Axiom proof_of_mpn_sub_1_return_wit_1 : mpn_sub_1_return_wit_1.
Axiom proof_of_mpn_sub_1_partial_solve_wit_1 : mpn_sub_1_partial_solve_wit_1.
Axiom proof_of_mpn_sub_1_partial_solve_wit_2 : mpn_sub_1_partial_solve_wit_2.
Axiom proof_of_mpn_sub_1_partial_solve_wit_3 : mpn_sub_1_partial_solve_wit_3.
Axiom proof_of_mpn_sub_1_partial_solve_wit_4 : mpn_sub_1_partial_solve_wit_4.
Axiom proof_of_mpn_sub_1_partial_solve_wit_5 : mpn_sub_1_partial_solve_wit_5.
Axiom proof_of_mpn_sub_1_partial_solve_wit_6 : mpn_sub_1_partial_solve_wit_6.
Axiom proof_of_mpn_sub_1_partial_solve_wit_7 : mpn_sub_1_partial_solve_wit_7.
Axiom proof_of_mpn_sub_1_which_implies_wit_1 : mpn_sub_1_which_implies_wit_1.
Axiom proof_of_mpn_sub_n_safety_wit_1 : mpn_sub_n_safety_wit_1.
Axiom proof_of_mpn_sub_n_safety_wit_2 : mpn_sub_n_safety_wit_2.
Axiom proof_of_mpn_sub_n_safety_wit_3 : mpn_sub_n_safety_wit_3.
Axiom proof_of_mpn_sub_n_safety_wit_4 : mpn_sub_n_safety_wit_4.
Axiom proof_of_mpn_sub_n_safety_wit_5 : mpn_sub_n_safety_wit_5.
Axiom proof_of_mpn_sub_n_safety_wit_6 : mpn_sub_n_safety_wit_6.
Axiom proof_of_mpn_sub_n_safety_wit_7 : mpn_sub_n_safety_wit_7.
Axiom proof_of_mpn_sub_n_safety_wit_8 : mpn_sub_n_safety_wit_8.
Axiom proof_of_mpn_sub_n_safety_wit_9 : mpn_sub_n_safety_wit_9.
Axiom proof_of_mpn_sub_n_safety_wit_10 : mpn_sub_n_safety_wit_10.
Axiom proof_of_mpn_sub_n_entail_wit_1 : mpn_sub_n_entail_wit_1.
Axiom proof_of_mpn_sub_n_entail_wit_2_1 : mpn_sub_n_entail_wit_2_1.
Axiom proof_of_mpn_sub_n_entail_wit_2_2 : mpn_sub_n_entail_wit_2_2.
Axiom proof_of_mpn_sub_n_entail_wit_2_3 : mpn_sub_n_entail_wit_2_3.
Axiom proof_of_mpn_sub_n_entail_wit_2_4 : mpn_sub_n_entail_wit_2_4.
Axiom proof_of_mpn_sub_n_return_wit_1 : mpn_sub_n_return_wit_1.
Axiom proof_of_mpn_sub_n_partial_solve_wit_1 : mpn_sub_n_partial_solve_wit_1.
Axiom proof_of_mpn_sub_n_partial_solve_wit_2 : mpn_sub_n_partial_solve_wit_2.
Axiom proof_of_mpn_sub_n_partial_solve_wit_3 : mpn_sub_n_partial_solve_wit_3.
Axiom proof_of_mpn_sub_n_partial_solve_wit_4 : mpn_sub_n_partial_solve_wit_4.
Axiom proof_of_mpn_sub_n_partial_solve_wit_5 : mpn_sub_n_partial_solve_wit_5.
Axiom proof_of_mpn_sub_n_partial_solve_wit_6 : mpn_sub_n_partial_solve_wit_6.
Axiom proof_of_mpn_sub_n_partial_solve_wit_7 : mpn_sub_n_partial_solve_wit_7.
Axiom proof_of_mpn_sub_n_which_implies_wit_1 : mpn_sub_n_which_implies_wit_1.
Axiom proof_of_mpn_sub_safety_wit_1 : mpn_sub_safety_wit_1.
Axiom proof_of_mpn_sub_entail_wit_1 : mpn_sub_entail_wit_1.
Axiom proof_of_mpn_sub_entail_wit_2 : mpn_sub_entail_wit_2.
Axiom proof_of_mpn_sub_return_wit_1 : mpn_sub_return_wit_1.
Axiom proof_of_mpn_sub_return_wit_2 : mpn_sub_return_wit_2.
Axiom proof_of_mpn_sub_partial_solve_wit_1 : mpn_sub_partial_solve_wit_1.
Axiom proof_of_mpn_sub_partial_solve_wit_2 : mpn_sub_partial_solve_wit_2.
Axiom proof_of_mpn_sub_partial_solve_wit_3 : mpn_sub_partial_solve_wit_3.
Axiom proof_of_mpn_sub_partial_solve_wit_4 : mpn_sub_partial_solve_wit_4.
Axiom proof_of_mpn_sub_partial_solve_wit_5 : mpn_sub_partial_solve_wit_5.
Axiom proof_of_mpn_sub_which_implies_wit_1 : mpn_sub_which_implies_wit_1.
Axiom proof_of_mpn_sub_which_implies_wit_2 : mpn_sub_which_implies_wit_2.
Axiom proof_of_mpn_sub_which_implies_wit_3 : mpn_sub_which_implies_wit_3.
Axiom proof_of_mpz_clear_return_wit_1 : mpz_clear_return_wit_1.
Axiom proof_of_mpz_clear_return_wit_2 : mpz_clear_return_wit_2.
Axiom proof_of_mpz_clear_partial_solve_wit_1 : mpz_clear_partial_solve_wit_1.
Axiom proof_of_mpz_clear_partial_solve_wit_2 : mpz_clear_partial_solve_wit_2.
Axiom proof_of_mpz_realloc_safety_wit_1 : mpz_realloc_safety_wit_1.
Axiom proof_of_mpz_realloc_safety_wit_2 : mpz_realloc_safety_wit_2.
Axiom proof_of_mpz_realloc_safety_wit_3 : mpz_realloc_safety_wit_3.
Axiom proof_of_mpz_realloc_return_wit_1 : mpz_realloc_return_wit_1.
Axiom proof_of_mpz_realloc_return_wit_2 : mpz_realloc_return_wit_2.
Axiom proof_of_mpz_realloc_return_wit_3 : mpz_realloc_return_wit_3.
Axiom proof_of_mpz_realloc_return_wit_4 : mpz_realloc_return_wit_4.
Axiom proof_of_mpz_realloc_partial_solve_wit_1 : mpz_realloc_partial_solve_wit_1.
Axiom proof_of_mpz_realloc_partial_solve_wit_2_pure : mpz_realloc_partial_solve_wit_2_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_2 : mpz_realloc_partial_solve_wit_2.
Axiom proof_of_mpz_realloc_partial_solve_wit_3_pure : mpz_realloc_partial_solve_wit_3_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_3 : mpz_realloc_partial_solve_wit_3.
Axiom proof_of_mpz_realloc_partial_solve_wit_4_pure : mpz_realloc_partial_solve_wit_4_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_4 : mpz_realloc_partial_solve_wit_4.
Axiom proof_of_mpz_realloc_partial_solve_wit_5_pure : mpz_realloc_partial_solve_wit_5_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_5 : mpz_realloc_partial_solve_wit_5.
Axiom proof_of_mrz_realloc_if_return_wit_1 : mrz_realloc_if_return_wit_1.
Axiom proof_of_mrz_realloc_if_return_wit_2 : mrz_realloc_if_return_wit_2.
Axiom proof_of_mrz_realloc_if_partial_solve_wit_1 : mrz_realloc_if_partial_solve_wit_1.
Axiom proof_of_mpz_sgn_safety_wit_1 : mpz_sgn_safety_wit_1.
Axiom proof_of_mpz_sgn_return_wit_1 : mpz_sgn_return_wit_1.
Axiom proof_of_mpz_sgn_return_wit_2 : mpz_sgn_return_wit_2.
Axiom proof_of_mpz_sgn_return_wit_3 : mpz_sgn_return_wit_3.
Axiom proof_of_mpz_sgn_partial_solve_wit_1 : mpz_sgn_partial_solve_wit_1.
Axiom proof_of_mpz_sgn_partial_solve_wit_2 : mpz_sgn_partial_solve_wit_2.
Axiom proof_of_mpz_swap_return_wit_1 : mpz_swap_return_wit_1.
Axiom proof_of_mpz_swap_partial_solve_wit_1 : mpz_swap_partial_solve_wit_1.
Axiom proof_of_mpz_swap_partial_solve_wit_2 : mpz_swap_partial_solve_wit_2.
Axiom proof_of_mpz_swap_partial_solve_wit_3 : mpz_swap_partial_solve_wit_3.
Axiom proof_of_mpz_abs_add_safety_wit_1 : mpz_abs_add_safety_wit_1.
Axiom proof_of_mpz_abs_add_safety_wit_2 : mpz_abs_add_safety_wit_2.
Axiom proof_of_mpz_abs_add_entail_wit_1_1 : mpz_abs_add_entail_wit_1_1.
Axiom proof_of_mpz_abs_add_entail_wit_1_2 : mpz_abs_add_entail_wit_1_2.
Axiom proof_of_mpz_abs_add_entail_wit_2 : mpz_abs_add_entail_wit_2.
Axiom proof_of_mpz_abs_add_return_wit_1 : mpz_abs_add_return_wit_1.
Axiom proof_of_mpz_abs_add_partial_solve_wit_1 : mpz_abs_add_partial_solve_wit_1.
Axiom proof_of_mpz_abs_add_partial_solve_wit_2_pure : mpz_abs_add_partial_solve_wit_2_pure.
Axiom proof_of_mpz_abs_add_partial_solve_wit_2 : mpz_abs_add_partial_solve_wit_2.
Axiom proof_of_mpz_abs_add_partial_solve_wit_3 : mpz_abs_add_partial_solve_wit_3.
Axiom proof_of_mpz_abs_add_partial_solve_wit_4_pure : mpz_abs_add_partial_solve_wit_4_pure.
Axiom proof_of_mpz_abs_add_partial_solve_wit_4 : mpz_abs_add_partial_solve_wit_4.
Axiom proof_of_mpz_abs_add_partial_solve_wit_5 : mpz_abs_add_partial_solve_wit_5.
Axiom proof_of_mpz_abs_add_partial_solve_wit_6 : mpz_abs_add_partial_solve_wit_6.
Axiom proof_of_mpz_abs_add_partial_solve_wit_7_pure : mpz_abs_add_partial_solve_wit_7_pure.
Axiom proof_of_mpz_abs_add_partial_solve_wit_7 : mpz_abs_add_partial_solve_wit_7.
Axiom proof_of_mpz_abs_add_partial_solve_wit_8_pure : mpz_abs_add_partial_solve_wit_8_pure.
Axiom proof_of_mpz_abs_add_partial_solve_wit_8 : mpz_abs_add_partial_solve_wit_8.
Axiom proof_of_mpz_abs_add_partial_solve_wit_9 : mpz_abs_add_partial_solve_wit_9.
Axiom proof_of_mpz_abs_sub_safety_wit_1 : mpz_abs_sub_safety_wit_1.
Axiom proof_of_mpz_abs_sub_safety_wit_2 : mpz_abs_sub_safety_wit_2.
Axiom proof_of_mpz_abs_sub_safety_wit_3 : mpz_abs_sub_safety_wit_3.
Axiom proof_of_mpz_abs_sub_safety_wit_4 : mpz_abs_sub_safety_wit_4.
Axiom proof_of_mpz_abs_sub_safety_wit_5 : mpz_abs_sub_safety_wit_5.
Axiom proof_of_mpz_abs_sub_safety_wit_6 : mpz_abs_sub_safety_wit_6.
Axiom proof_of_mpz_abs_sub_safety_wit_7 : mpz_abs_sub_safety_wit_7.
Axiom proof_of_mpz_abs_sub_safety_wit_8 : mpz_abs_sub_safety_wit_8.
Axiom proof_of_mpz_abs_sub_safety_wit_9 : mpz_abs_sub_safety_wit_9.
Axiom proof_of_mpz_abs_sub_safety_wit_10 : mpz_abs_sub_safety_wit_10.
Axiom proof_of_mpz_abs_sub_safety_wit_11 : mpz_abs_sub_safety_wit_11.
Axiom proof_of_mpz_abs_sub_safety_wit_12 : mpz_abs_sub_safety_wit_12.
Axiom proof_of_mpz_abs_sub_entail_wit_1 : mpz_abs_sub_entail_wit_1.
Axiom proof_of_mpz_abs_sub_entail_wit_2 : mpz_abs_sub_entail_wit_2.
Axiom proof_of_mpz_abs_sub_entail_wit_3 : mpz_abs_sub_entail_wit_3.
Axiom proof_of_mpz_abs_sub_entail_wit_4 : mpz_abs_sub_entail_wit_4.
Axiom proof_of_mpz_abs_sub_return_wit_1 : mpz_abs_sub_return_wit_1.
Axiom proof_of_mpz_abs_sub_return_wit_2 : mpz_abs_sub_return_wit_2.
Axiom proof_of_mpz_abs_sub_return_wit_3 : mpz_abs_sub_return_wit_3.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_1 : mpz_abs_sub_partial_solve_wit_1.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_2_pure : mpz_abs_sub_partial_solve_wit_2_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_2 : mpz_abs_sub_partial_solve_wit_2.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_3 : mpz_abs_sub_partial_solve_wit_3.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_4_pure : mpz_abs_sub_partial_solve_wit_4_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_4 : mpz_abs_sub_partial_solve_wit_4.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_5_pure : mpz_abs_sub_partial_solve_wit_5_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_5 : mpz_abs_sub_partial_solve_wit_5.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_6_pure : mpz_abs_sub_partial_solve_wit_6_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_6 : mpz_abs_sub_partial_solve_wit_6.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_7_pure : mpz_abs_sub_partial_solve_wit_7_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_7 : mpz_abs_sub_partial_solve_wit_7.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_8_pure : mpz_abs_sub_partial_solve_wit_8_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_8 : mpz_abs_sub_partial_solve_wit_8.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_9_pure : mpz_abs_sub_partial_solve_wit_9_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_9 : mpz_abs_sub_partial_solve_wit_9.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_10_pure : mpz_abs_sub_partial_solve_wit_10_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_10 : mpz_abs_sub_partial_solve_wit_10.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_11_pure : mpz_abs_sub_partial_solve_wit_11_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_11 : mpz_abs_sub_partial_solve_wit_11.
Axiom proof_of_mpz_add_safety_wit_1 : mpz_add_safety_wit_1.
Axiom proof_of_mpz_add_safety_wit_2 : mpz_add_safety_wit_2.
Axiom proof_of_mpz_add_safety_wit_3 : mpz_add_safety_wit_3.
Axiom proof_of_mpz_add_safety_wit_4 : mpz_add_safety_wit_4.
Axiom proof_of_mpz_add_safety_wit_5 : mpz_add_safety_wit_5.
Axiom proof_of_mpz_add_return_wit_1 : mpz_add_return_wit_1.
Axiom proof_of_mpz_add_return_wit_2 : mpz_add_return_wit_2.
Axiom proof_of_mpz_add_return_wit_3 : mpz_add_return_wit_3.
Axiom proof_of_mpz_add_return_wit_4 : mpz_add_return_wit_4.
Axiom proof_of_mpz_add_partial_solve_wit_1 : mpz_add_partial_solve_wit_1.
Axiom proof_of_mpz_add_partial_solve_wit_2 : mpz_add_partial_solve_wit_2.
Axiom proof_of_mpz_add_partial_solve_wit_3 : mpz_add_partial_solve_wit_3.
Axiom proof_of_mpz_add_partial_solve_wit_4 : mpz_add_partial_solve_wit_4.
Axiom proof_of_mpz_add_partial_solve_wit_5 : mpz_add_partial_solve_wit_5.
Axiom proof_of_mpz_add_partial_solve_wit_6 : mpz_add_partial_solve_wit_6.
Axiom proof_of_mpz_add_partial_solve_wit_7 : mpz_add_partial_solve_wit_7.
Axiom proof_of_mpz_add_partial_solve_wit_8 : mpz_add_partial_solve_wit_8.
Axiom proof_of_mpz_add_partial_solve_wit_9 : mpz_add_partial_solve_wit_9.
Axiom proof_of_mpz_add_partial_solve_wit_10 : mpz_add_partial_solve_wit_10.
Axiom proof_of_mpz_sub_safety_wit_1 : mpz_sub_safety_wit_1.
Axiom proof_of_mpz_sub_safety_wit_2 : mpz_sub_safety_wit_2.
Axiom proof_of_mpz_sub_safety_wit_3 : mpz_sub_safety_wit_3.
Axiom proof_of_mpz_sub_safety_wit_4 : mpz_sub_safety_wit_4.
Axiom proof_of_mpz_sub_safety_wit_5 : mpz_sub_safety_wit_5.
Axiom proof_of_mpz_sub_return_wit_1 : mpz_sub_return_wit_1.
Axiom proof_of_mpz_sub_return_wit_2 : mpz_sub_return_wit_2.
Axiom proof_of_mpz_sub_return_wit_3 : mpz_sub_return_wit_3.
Axiom proof_of_mpz_sub_return_wit_4 : mpz_sub_return_wit_4.
Axiom proof_of_mpz_sub_partial_solve_wit_1 : mpz_sub_partial_solve_wit_1.
Axiom proof_of_mpz_sub_partial_solve_wit_2 : mpz_sub_partial_solve_wit_2.
Axiom proof_of_mpz_sub_partial_solve_wit_3 : mpz_sub_partial_solve_wit_3.
Axiom proof_of_mpz_sub_partial_solve_wit_4 : mpz_sub_partial_solve_wit_4.
Axiom proof_of_mpz_sub_partial_solve_wit_5 : mpz_sub_partial_solve_wit_5.
Axiom proof_of_mpz_sub_partial_solve_wit_6 : mpz_sub_partial_solve_wit_6.
Axiom proof_of_mpz_sub_partial_solve_wit_7 : mpz_sub_partial_solve_wit_7.
Axiom proof_of_mpz_sub_partial_solve_wit_8 : mpz_sub_partial_solve_wit_8.
Axiom proof_of_mpz_sub_partial_solve_wit_9 : mpz_sub_partial_solve_wit_9.
Axiom proof_of_mpz_sub_partial_solve_wit_10 : mpz_sub_partial_solve_wit_10.
Axiom proof_of_mpn_sub_implementation_entail_default : mpn_sub_implementation_entail_default.
Axiom proof_of_mpn_sub_n_implementation_entail_default : mpn_sub_n_implementation_entail_default.
Axiom proof_of_mpn_add_n_implementation_entail_default : mpn_add_n_implementation_entail_default.

End VC_Correct.
