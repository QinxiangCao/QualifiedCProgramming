From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.ge Require Import row_scale_mod_gmp_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import row_scale_mod_gmp_c_program_spec.
Import row_scale_mod_gmp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac_scope.

(*----- Function row_scale_mod_gmp -----*)

Definition row_scale_mod_gmp_safety_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition row_scale_mod_gmp_safety_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition row_scale_mod_gmp_safety_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition row_scale_mod_gmp_safety_wit_4 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition row_scale_mod_gmp_safety_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((row * cols ) + j )) ”
.

Definition row_scale_mod_gmp_safety_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((row * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row * cols )) ”
.

Definition row_scale_mod_gmp_safety_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= row)) (PreH15 : (row < n)) (PreH16 : (0 <= zinv)) (PreH17 : (zinv < zp)) (PreH18 : (0 <= j)) (PreH19 : (j <= cols)) (PreH20 : (0 <= ((row * cols ) + j ))) (PreH21 : (((row * cols ) + j ) < (n * cols ))) (PreH22 : (INT_MIN <= (row * cols ))) (PreH23 : ((row * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((row * cols ) + j ))) (PreH25 : (((row * cols ) + j ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((row * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition row_scale_mod_gmp_safety_wit_8 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= row)) (PreH15 : (row < n)) (PreH16 : (0 <= zinv)) (PreH17 : (zinv < zp)) (PreH18 : (0 <= j)) (PreH19 : (j <= cols)) (PreH20 : (0 <= ((row * cols ) + j ))) (PreH21 : (((row * cols ) + j ) < (n * cols ))) (PreH22 : (INT_MIN <= (row * cols ))) (PreH23 : ((row * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((row * cols ) + j ))) (PreH25 : (((row * cols ) + j ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((row * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition row_scale_mod_gmp_entail_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  EX (lcur: (@list Z))  (tv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (0 <= ((row * (n + 1 ) ) + 0 )) ”
  &&  “ (((row * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= (row * (n + 1 ) )) ”
  &&  “ ((row * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * (n + 1 ) ) + 0 )) ”
  &&  “ (((row * (n + 1 ) ) + 0 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  “ (row_scale_prefix lcur n (n + 1 ) M zp row zinv 0 ) ”
  &&  (store_Z retval tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  TT && emp 
|--
  “ (row_scale_prefix l n (n + 1 ) M zp row zinv 0 ) ”
  &&  “ (((row * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  emp
).

Definition row_scale_mod_gmp_entail_wit_1_split_goal_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  (row_scale_prefix l n (n + 1 ) M zp row zinv 0 )
.

Definition row_scale_mod_gmp_entail_wit_1_split_goal_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  (((row * (n + 1 ) ) + 0 ) < (n * (n + 1 ) ))
.

Definition row_scale_mod_gmp_entail_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= row)) (PreH15 : (row < n)) (PreH16 : (0 <= zinv)) (PreH17 : (zinv < zp)) (PreH18 : (0 <= j)) (PreH19 : (j <= cols)) (PreH20 : (0 <= ((row * cols ) + j ))) (PreH21 : (((row * cols ) + j ) < (n * cols ))) (PreH22 : (INT_MIN <= (row * cols ))) (PreH23 : ((row * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((row * cols ) + j ))) (PreH25 : (((row * cols ) + j ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((row * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
|--
  (EX (lcur_2: (@list Z))  (tv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ (0 <= ((row * cols ) + (j + 1 ) )) ”
  &&  “ (((row * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + (j + 1 ) )) ”
  &&  “ (((row * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur_2 n cols M zp row zinv (j + 1 ) ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (tv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + (j + 1 ) )) ”
  &&  “ (((row * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur_2 n cols M zp row zinv (j + 1 ) ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur_2 ))
.

Definition row_scale_mod_gmp_return_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_scale_mod_gmp_return_wit_2 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_scale_mod_gmp_partial_solve_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_scale_mod_gmp_partial_solve_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_scale_mod_gmp_partial_solve_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z v tv )
  **  (store_Z (aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))) ((@Znth Z) (((row * cols ) + j )) (lcur) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_missing_i aug ((row * cols ) + j ) 0 (n * cols ) lcur )
  **  (store_Z p zp )
.

Definition row_scale_mod_gmp_partial_solve_wit_4_pure :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((row * (n + 1 ) ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (cols >= INT_MIN)) (PreH7 : (row >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (((row * cols ) + j ) >= INT_MIN)) (PreH10 : (j < cols)) (PreH11 : (aug <> 0)) (PreH12 : (p <> 0)) (PreH13 : (inv <> 0)) (PreH14 : (v <> 0)) (PreH15 : (cols = (n + 1 ))) (PreH16 : (cols = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (zp > 0)) (PreH20 : (0 <= (n * cols ))) (PreH21 : ((n * cols ) <= INT_MAX)) (PreH22 : (0 <= row)) (PreH23 : (row < n)) (PreH24 : (0 <= zinv)) (PreH25 : (zinv < zp)) (PreH26 : (0 <= j)) (PreH27 : (j <= cols)) (PreH28 : (0 <= ((row * cols ) + j ))) (PreH29 : (((row * cols ) + j ) < (n * cols ))) (PreH30 : (INT_MIN <= (row * cols ))) (PreH31 : ((row * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((row * cols ) + j ))) (PreH33 : (((row * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((row * (n + 1 ) ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
).

Definition row_scale_mod_gmp_partial_solve_wit_4_pure_split_goal_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (cols >= INT_MIN)) (PreH7 : (row >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (((row * cols ) + j ) >= INT_MIN)) (PreH10 : (j < cols)) (PreH11 : (aug <> 0)) (PreH12 : (p <> 0)) (PreH13 : (inv <> 0)) (PreH14 : (v <> 0)) (PreH15 : (cols = (n + 1 ))) (PreH16 : (cols = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (zp > 0)) (PreH20 : (0 <= (n * cols ))) (PreH21 : ((n * cols ) <= INT_MAX)) (PreH22 : (0 <= row)) (PreH23 : (row < n)) (PreH24 : (0 <= zinv)) (PreH25 : (zinv < zp)) (PreH26 : (0 <= j)) (PreH27 : (j <= cols)) (PreH28 : (0 <= ((row * cols ) + j ))) (PreH29 : (((row * cols ) + j ) < (n * cols ))) (PreH30 : (INT_MIN <= (row * cols ))) (PreH31 : ((row * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((row * cols ) + j ))) (PreH33 : (((row * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((row * (n + 1 ) ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
.

Definition row_scale_mod_gmp_partial_solve_wit_4_aux :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  (store_Z p zp )
|--
  “ ((aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
  &&  “ (zp > 0) ”
  &&  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z (aug + (((row * cols ) + j ) * sizeof( struct "__mpz_struct" ))) ((@Znth Z) (((row * cols ) + j )) (lcur) (0)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (mpz_missing_i aug ((row * cols ) + j ) 0 (n * cols ) lcur )
  **  (store_Z inv zinv )
.

Definition row_scale_mod_gmp_partial_solve_wit_4 := row_scale_mod_gmp_partial_solve_wit_4_pure -> row_scale_mod_gmp_partial_solve_wit_4_aux.

Definition row_scale_mod_gmp_partial_solve_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_scale_mod_gmp_partial_solve_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_scale_mod_gmp_partial_solve_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_scale_mod_gmp_partial_solve_wit_8 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_row_scale_mod_gmp_safety_wit_1 : row_scale_mod_gmp_safety_wit_1.
Axiom proof_of_row_scale_mod_gmp_safety_wit_2 : row_scale_mod_gmp_safety_wit_2.
Axiom proof_of_row_scale_mod_gmp_safety_wit_3 : row_scale_mod_gmp_safety_wit_3.
Axiom proof_of_row_scale_mod_gmp_safety_wit_4 : row_scale_mod_gmp_safety_wit_4.
Axiom proof_of_row_scale_mod_gmp_safety_wit_5 : row_scale_mod_gmp_safety_wit_5.
Axiom proof_of_row_scale_mod_gmp_safety_wit_6 : row_scale_mod_gmp_safety_wit_6.
Axiom proof_of_row_scale_mod_gmp_safety_wit_7 : row_scale_mod_gmp_safety_wit_7.
Axiom proof_of_row_scale_mod_gmp_safety_wit_8 : row_scale_mod_gmp_safety_wit_8.
Axiom proof_of_row_scale_mod_gmp_entail_wit_1 : row_scale_mod_gmp_entail_wit_1.
Axiom proof_of_row_scale_mod_gmp_entail_wit_2 : row_scale_mod_gmp_entail_wit_2.
Axiom proof_of_row_scale_mod_gmp_return_wit_1 : row_scale_mod_gmp_return_wit_1.
Axiom proof_of_row_scale_mod_gmp_return_wit_2 : row_scale_mod_gmp_return_wit_2.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_1 : row_scale_mod_gmp_partial_solve_wit_1.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_2 : row_scale_mod_gmp_partial_solve_wit_2.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_3 : row_scale_mod_gmp_partial_solve_wit_3.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_4_pure : row_scale_mod_gmp_partial_solve_wit_4_pure.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_4 : row_scale_mod_gmp_partial_solve_wit_4.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_5 : row_scale_mod_gmp_partial_solve_wit_5.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_6 : row_scale_mod_gmp_partial_solve_wit_6.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_7 : row_scale_mod_gmp_partial_solve_wit_7.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_8 : row_scale_mod_gmp_partial_solve_wit_8.

End VC_Correct.
