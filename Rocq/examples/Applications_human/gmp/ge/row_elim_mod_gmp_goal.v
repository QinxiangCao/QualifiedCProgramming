From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.ge Require Import row_elim_mod_gmp_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import row_elim_mod_gmp_c_program_spec.
Import row_elim_mod_gmp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac_scope.

(*----- Function row_elim_mod_gmp -----*)

Definition row_elim_mod_gmp_safety_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (factor <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= pivot)) (PreH10 : (pivot < n)) (PreH11 : (0 <= target)) (PreH12 : (target < n)) (PreH13 : (pivot <> target)) (PreH14 : (0 <= zfactor)) (PreH15 : (zfactor < zp)) (PreH16 : (rep_matrix l n (n + 1 ) M )) (PreH17 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition row_elim_mod_gmp_safety_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (factor <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= pivot)) (PreH10 : (pivot < n)) (PreH11 : (0 <= target)) (PreH12 : (target < n)) (PreH13 : (pivot <> target)) (PreH14 : (0 <= zfactor)) (PreH15 : (zfactor < zp)) (PreH16 : (rep_matrix l n (n + 1 ) M )) (PreH17 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition row_elim_mod_gmp_safety_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (factor <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= pivot)) (PreH10 : (pivot < n)) (PreH11 : (0 <= target)) (PreH12 : (target < n)) (PreH13 : (pivot <> target)) (PreH14 : (0 <= zfactor)) (PreH15 : (zfactor < zp)) (PreH16 : (rep_matrix l n (n + 1 ) M )) (PreH17 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition row_elim_mod_gmp_safety_wit_4 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (0 <= ((pivot * cols ) + j ))) (PreH25 : (((pivot * cols ) + j ) < (n * cols ))) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition row_elim_mod_gmp_safety_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (j >= cols)) (PreH25 : (INT_MIN <= (target * cols ))) (PreH26 : ((target * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((target * cols ) + j ))) (PreH30 : (((target * cols ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH32 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M )) (PreH34 : (mat_mod zp n cols M )) (PreH35 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition row_elim_mod_gmp_safety_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (j >= cols)) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition row_elim_mod_gmp_safety_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((target * cols ) + j )) ”
.

Definition row_elim_mod_gmp_safety_wit_8 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((target * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (target * cols )) ”
.

Definition row_elim_mod_gmp_safety_wit_9 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((( &( "pidx" ) )) # Int  |->_)
  **  ((( &( "idx" ) )) # Int  |-> ((target * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pivot * cols ) + j )) ”
.

Definition row_elim_mod_gmp_safety_wit_10 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((( &( "pidx" ) )) # Int  |->_)
  **  ((( &( "idx" ) )) # Int  |-> ((target * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot * cols )) ”
.

Definition row_elim_mod_gmp_safety_wit_11 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (prod_2 <> 0)) (PreH7 : (v <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (zp > 0)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= pivot)) (PreH16 : (pivot < n)) (PreH17 : (0 <= target)) (PreH18 : (target < n)) (PreH19 : (pivot <> target)) (PreH20 : (0 <= zfactor)) (PreH21 : (zfactor < zp)) (PreH22 : (0 <= j)) (PreH23 : (j <= cols)) (PreH24 : (0 <= ((target * cols ) + j ))) (PreH25 : (((target * cols ) + j ) < (n * cols ))) (PreH26 : (0 <= ((pivot * cols ) + j ))) (PreH27 : (((pivot * cols ) + j ) < (n * cols ))) (PreH28 : (INT_MIN <= (target * cols ))) (PreH29 : ((target * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= (pivot * cols ))) (PreH31 : ((pivot * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((target * cols ) + j ))) (PreH33 : (((target * cols ) + j ) <= INT_MAX)) (PreH34 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH35 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH36 : (rep_matrix l n cols M )) (PreH37 : (mat_mod zp n cols M )) (PreH38 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((target * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z p zp )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (store_Z factor zfactor )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + j ))
  **  ((( &( "idx" ) )) # Int  |-> ((target * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition row_elim_mod_gmp_safety_wit_12 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (prod_2 <> 0)) (PreH7 : (v <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (zp > 0)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= pivot)) (PreH16 : (pivot < n)) (PreH17 : (0 <= target)) (PreH18 : (target < n)) (PreH19 : (pivot <> target)) (PreH20 : (0 <= zfactor)) (PreH21 : (zfactor < zp)) (PreH22 : (0 <= j)) (PreH23 : (j <= cols)) (PreH24 : (0 <= ((target * cols ) + j ))) (PreH25 : (((target * cols ) + j ) < (n * cols ))) (PreH26 : (0 <= ((pivot * cols ) + j ))) (PreH27 : (((pivot * cols ) + j ) < (n * cols ))) (PreH28 : (INT_MIN <= (target * cols ))) (PreH29 : ((target * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= (pivot * cols ))) (PreH31 : ((pivot * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((target * cols ) + j ))) (PreH33 : (((target * cols ) + j ) <= INT_MAX)) (PreH34 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH35 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH36 : (rep_matrix l n cols M )) (PreH37 : (mat_mod zp n cols M )) (PreH38 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((target * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z p zp )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (store_Z factor zfactor )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + j ))
  **  ((( &( "idx" ) )) # Int  |-> ((target * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition row_elim_mod_gmp_entail_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (zp > 0)) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (0 <= pivot)) (PreH12 : (pivot < n)) (PreH13 : (0 <= target)) (PreH14 : (target < n)) (PreH15 : (pivot <> target)) (PreH16 : (0 <= zfactor)) (PreH17 : (zfactor < zp)) (PreH18 : (rep_matrix l n (n + 1 ) M )) (PreH19 : (mat_mod zp n (n + 1 ) M )),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  EX (lcur: (@list Z))  (zprod: Z)  (zv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (0 <= ((target * (n + 1 ) ) + 0 )) ”
  &&  “ (((target * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  “ (0 <= ((pivot * (n + 1 ) ) + 0 )) ”
  &&  “ (((pivot * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= (target * (n + 1 ) )) ”
  &&  “ ((target * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * (n + 1 ) )) ”
  &&  “ ((pivot * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * (n + 1 ) ) + 0 )) ”
  &&  “ (((target * (n + 1 ) ) + 0 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * (n + 1 ) ) + 0 )) ”
  &&  “ (((pivot * (n + 1 ) ) + 0 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  “ (row_elim_prefix lcur n (n + 1 ) M zp pivot target zfactor 0 ) ”
  &&  (store_Z retval_2 zv )
  **  (store_Z retval zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (zp > 0)) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (0 <= pivot)) (PreH12 : (pivot < n)) (PreH13 : (0 <= target)) (PreH14 : (target < n)) (PreH15 : (pivot <> target)) (PreH16 : (0 <= zfactor)) (PreH17 : (zfactor < zp)) (PreH18 : (rep_matrix l n (n + 1 ) M )) (PreH19 : (mat_mod zp n (n + 1 ) M )),
  TT && emp 
|--
  “ (row_elim_prefix l n (n + 1 ) M zp pivot target zfactor 0 ) ”
  &&  “ (((pivot * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  “ (((target * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  emp
).

Definition row_elim_mod_gmp_entail_wit_1_split_goal_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (zp > 0)) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (0 <= pivot)) (PreH12 : (pivot < n)) (PreH13 : (0 <= target)) (PreH14 : (target < n)) (PreH15 : (pivot <> target)) (PreH16 : (0 <= zfactor)) (PreH17 : (zfactor < zp)) (PreH18 : (rep_matrix l n (n + 1 ) M )) (PreH19 : (mat_mod zp n (n + 1 ) M )),
  (row_elim_prefix l n (n + 1 ) M zp pivot target zfactor 0 )
.

Definition row_elim_mod_gmp_entail_wit_1_split_goal_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (zp > 0)) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (0 <= pivot)) (PreH12 : (pivot < n)) (PreH13 : (0 <= target)) (PreH14 : (target < n)) (PreH15 : (pivot <> target)) (PreH16 : (0 <= zfactor)) (PreH17 : (zfactor < zp)) (PreH18 : (rep_matrix l n (n + 1 ) M )) (PreH19 : (mat_mod zp n (n + 1 ) M )),
  (((pivot * (n + 1 ) ) + 0 ) < (n * (n + 1 ) ))
.

Definition row_elim_mod_gmp_entail_wit_1_split_goal_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (zp > 0)) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (0 <= pivot)) (PreH12 : (pivot < n)) (PreH13 : (0 <= target)) (PreH14 : (target < n)) (PreH15 : (pivot <> target)) (PreH16 : (0 <= zfactor)) (PreH17 : (zfactor < zp)) (PreH18 : (rep_matrix l n (n + 1 ) M )) (PreH19 : (mat_mod zp n (n + 1 ) M )),
  (((target * (n + 1 ) ) + 0 ) < (n * (n + 1 ) ))
.

Definition row_elim_mod_gmp_entail_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (prod_2 <> 0)) (PreH7 : (v <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (zp > 0)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= pivot)) (PreH16 : (pivot < n)) (PreH17 : (0 <= target)) (PreH18 : (target < n)) (PreH19 : (pivot <> target)) (PreH20 : (0 <= zfactor)) (PreH21 : (zfactor < zp)) (PreH22 : (0 <= j)) (PreH23 : (j <= cols)) (PreH24 : (0 <= ((target * cols ) + j ))) (PreH25 : (((target * cols ) + j ) < (n * cols ))) (PreH26 : (0 <= ((pivot * cols ) + j ))) (PreH27 : (((pivot * cols ) + j ) < (n * cols ))) (PreH28 : (INT_MIN <= (target * cols ))) (PreH29 : ((target * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= (pivot * cols ))) (PreH31 : ((pivot * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((target * cols ) + j ))) (PreH33 : (((target * cols ) + j ) <= INT_MAX)) (PreH34 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH35 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH36 : (rep_matrix l n cols M )) (PreH37 : (mat_mod zp n cols M )) (PreH38 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((target * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z p zp )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (store_Z factor zfactor )
|--
  (EX (lcur_2: (@list Z))  (zprod: Z)  (zv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (0 <= ((pivot * cols ) + (j + 1 ) )) ”
  &&  “ (((pivot * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + (j + 1 ) )) ”
  &&  “ (((target * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + (j + 1 ) )) ”
  &&  “ (((pivot * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur_2 n cols M zp pivot target zfactor (j + 1 ) ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (zprod: Z)  (zv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + (j + 1 ) )) ”
  &&  “ (((target * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + (j + 1 ) )) ”
  &&  “ (((pivot * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur_2 n cols M zp pivot target zfactor (j + 1 ) ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (zprod: Z)  (zv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ (0 <= ((target * cols ) + (j + 1 ) )) ”
  &&  “ (((target * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + (j + 1 ) )) ”
  &&  “ (((pivot * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + (j + 1 ) )) ”
  &&  “ (((target * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + (j + 1 ) )) ”
  &&  “ (((pivot * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur_2 n cols M zp pivot target zfactor (j + 1 ) ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (zprod: Z)  (zv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ (0 <= ((target * cols ) + (j + 1 ) )) ”
  &&  “ (((target * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + (j + 1 ) )) ”
  &&  “ (((target * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + (j + 1 ) )) ”
  &&  “ (((pivot * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur_2 n cols M zp pivot target zfactor (j + 1 ) ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur_2 ))
.

Definition row_elim_mod_gmp_return_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (0 <= ((pivot * cols ) + j ))) (PreH25 : (((pivot * cols ) + j ) < (n * cols ))) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (0 <= ((pivot * cols ) + j ))) (PreH25 : (((pivot * cols ) + j ) < (n * cols ))) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_elim_mod_gmp_return_wit_2 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (j >= cols)) (PreH25 : (INT_MIN <= (target * cols ))) (PreH26 : ((target * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((target * cols ) + j ))) (PreH30 : (((target * cols ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH32 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M )) (PreH34 : (mat_mod zp n cols M )) (PreH35 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (j >= cols)) (PreH25 : (INT_MIN <= (target * cols ))) (PreH26 : ((target * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((target * cols ) + j ))) (PreH30 : (((target * cols ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH32 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M )) (PreH34 : (mat_mod zp n cols M )) (PreH35 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_elim_mod_gmp_return_wit_3 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_elim_mod_gmp_return_wit_4 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (j >= cols)) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (j >= cols)) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_elim_mod_gmp_partial_solve_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (factor <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= pivot)) (PreH10 : (pivot < n)) (PreH11 : (0 <= target)) (PreH12 : (target < n)) (PreH13 : (pivot <> target)) (PreH14 : (0 <= zfactor)) (PreH15 : (zfactor < zp)) (PreH16 : (rep_matrix l n (n + 1 ) M )) (PreH17 : (mat_mod zp n (n + 1 ) M )),
  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_elim_mod_gmp_partial_solve_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= pivot)) (PreH11 : (pivot < n)) (PreH12 : (0 <= target)) (PreH13 : (target < n)) (PreH14 : (pivot <> target)) (PreH15 : (0 <= zfactor)) (PreH16 : (zfactor < zp)) (PreH17 : (rep_matrix l n (n + 1 ) M )) (PreH18 : (mat_mod zp n (n + 1 ) M )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_elim_mod_gmp_partial_solve_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= pivot)) (PreH11 : (pivot < n)) (PreH12 : (0 <= target)) (PreH13 : (target < n)) (PreH14 : (pivot <> target)) (PreH15 : (0 <= zfactor)) (PreH16 : (zfactor < zp)) (PreH17 : (rep_matrix l n (n + 1 ) M )) (PreH18 : (mat_mod zp n (n + 1 ) M )),
  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_elim_mod_gmp_partial_solve_wit_4 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (zp > 0)) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (0 <= pivot)) (PreH12 : (pivot < n)) (PreH13 : (0 <= target)) (PreH14 : (target < n)) (PreH15 : (pivot <> target)) (PreH16 : (0 <= zfactor)) (PreH17 : (zfactor < zp)) (PreH18 : (rep_matrix l n (n + 1 ) M )) (PreH19 : (mat_mod zp n (n + 1 ) M )),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_elim_mod_gmp_partial_solve_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z prod_2 zprod )
  **  (store_Z factor zfactor )
  **  (store_Z (aug + (((pivot * cols ) + j ) * sizeof( struct "__mpz_struct" ))) ((@Znth Z) (((pivot * cols ) + j )) (lcur) (0)) )
  **  (mpz_missing_i aug ((pivot * cols ) + j ) 0 (n * cols ) lcur )
  **  (store_Z v zv )
  **  (store_Z p zp )
.

Definition row_elim_mod_gmp_partial_solve_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * cols ) + j )) (lcur) (0)) ) )
  **  (store_Z factor zfactor )
  **  (store_Z v zv )
  **  (store_Z p zp )
|--
  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z v zv )
  **  (store_Z (aug + (((target * cols ) + j ) * sizeof( struct "__mpz_struct" ))) ((@Znth Z) (((target * cols ) + j )) (lcur) (0)) )
  **  (mpz_missing_i aug ((target * cols ) + j ) 0 (n * cols ) lcur )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * cols ) + j )) (lcur) (0)) ) )
  **  (store_Z factor zfactor )
  **  (store_Z p zp )
.

Definition row_elim_mod_gmp_partial_solve_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v ((@Znth Z) (((target * cols ) + j )) (lcur) (0)) )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * cols ) + j )) (lcur) (0)) ) )
  **  (store_Z factor zfactor )
  **  (store_Z p zp )
|--
  “ (v = v) ”
  &&  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z v ((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (mpz_array aug (n * cols ) lcur )
  **  (store_Z factor zfactor )
  **  (store_Z p zp )
.

Definition row_elim_mod_gmp_partial_solve_wit_8_pure :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (mpz_array aug (n * cols ) lcur )
  **  (store_Z factor zfactor )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + j ))
  **  ((( &( "idx" ) )) # Int  |-> ((target * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((target * (n + 1 ) ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (target <= INT_MAX)) (PreH4 : (pivot <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (target >= INT_MIN)) (PreH9 : (pivot >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((target * cols ) + j ) >= INT_MIN)) (PreH12 : (((pivot * cols ) + j ) >= INT_MIN)) (PreH13 : (j < cols)) (PreH14 : (aug <> 0)) (PreH15 : (p <> 0)) (PreH16 : (factor <> 0)) (PreH17 : (prod_2 <> 0)) (PreH18 : (v <> 0)) (PreH19 : (cols = (n + 1 ))) (PreH20 : (cols = (n + 1 ))) (PreH21 : (0 <= n)) (PreH22 : (n <= 256)) (PreH23 : (zp > 0)) (PreH24 : (0 <= (n * cols ))) (PreH25 : ((n * cols ) <= INT_MAX)) (PreH26 : (0 <= pivot)) (PreH27 : (pivot < n)) (PreH28 : (0 <= target)) (PreH29 : (target < n)) (PreH30 : (pivot <> target)) (PreH31 : (0 <= zfactor)) (PreH32 : (zfactor < zp)) (PreH33 : (0 <= j)) (PreH34 : (j <= cols)) (PreH35 : (0 <= ((target * cols ) + j ))) (PreH36 : (((target * cols ) + j ) < (n * cols ))) (PreH37 : (0 <= ((pivot * cols ) + j ))) (PreH38 : (((pivot * cols ) + j ) < (n * cols ))) (PreH39 : (INT_MIN <= (target * cols ))) (PreH40 : ((target * cols ) <= INT_MAX)) (PreH41 : (INT_MIN <= (pivot * cols ))) (PreH42 : ((pivot * cols ) <= INT_MAX)) (PreH43 : (INT_MIN <= ((target * cols ) + j ))) (PreH44 : (((target * cols ) + j ) <= INT_MAX)) (PreH45 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH46 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH47 : (rep_matrix l n cols M )) (PreH48 : (mat_mod zp n cols M )) (PreH49 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (mpz_array aug (n * cols ) lcur )
  **  (store_Z factor zfactor )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + j ))
  **  ((( &( "idx" ) )) # Int  |-> ((target * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((target * (n + 1 ) ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
).

Definition row_elim_mod_gmp_partial_solve_wit_8_pure_split_goal_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (target <= INT_MAX)) (PreH4 : (pivot <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (j >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (target >= INT_MIN)) (PreH9 : (pivot >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((target * cols ) + j ) >= INT_MIN)) (PreH12 : (((pivot * cols ) + j ) >= INT_MIN)) (PreH13 : (j < cols)) (PreH14 : (aug <> 0)) (PreH15 : (p <> 0)) (PreH16 : (factor <> 0)) (PreH17 : (prod_2 <> 0)) (PreH18 : (v <> 0)) (PreH19 : (cols = (n + 1 ))) (PreH20 : (cols = (n + 1 ))) (PreH21 : (0 <= n)) (PreH22 : (n <= 256)) (PreH23 : (zp > 0)) (PreH24 : (0 <= (n * cols ))) (PreH25 : ((n * cols ) <= INT_MAX)) (PreH26 : (0 <= pivot)) (PreH27 : (pivot < n)) (PreH28 : (0 <= target)) (PreH29 : (target < n)) (PreH30 : (pivot <> target)) (PreH31 : (0 <= zfactor)) (PreH32 : (zfactor < zp)) (PreH33 : (0 <= j)) (PreH34 : (j <= cols)) (PreH35 : (0 <= ((target * cols ) + j ))) (PreH36 : (((target * cols ) + j ) < (n * cols ))) (PreH37 : (0 <= ((pivot * cols ) + j ))) (PreH38 : (((pivot * cols ) + j ) < (n * cols ))) (PreH39 : (INT_MIN <= (target * cols ))) (PreH40 : ((target * cols ) <= INT_MAX)) (PreH41 : (INT_MIN <= (pivot * cols ))) (PreH42 : ((pivot * cols ) <= INT_MAX)) (PreH43 : (INT_MIN <= ((target * cols ) + j ))) (PreH44 : (((target * cols ) + j ) <= INT_MAX)) (PreH45 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH46 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH47 : (rep_matrix l n cols M )) (PreH48 : (mat_mod zp n cols M )) (PreH49 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (mpz_array aug (n * cols ) lcur )
  **  (store_Z factor zfactor )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + j ))
  **  ((( &( "idx" ) )) # Int  |-> ((target * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "prod" ) )) # Ptr  |-> prod_2)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((target * (n + 1 ) ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
.

Definition row_elim_mod_gmp_partial_solve_wit_8_aux :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (mpz_array aug (n * cols ) lcur )
  **  (store_Z factor zfactor )
  **  (store_Z p zp )
|--
  “ ((aug + (((target * cols ) + j ) * sizeof( struct "__mpz_struct" ))) <> 0) ”
  &&  “ (zp > 0) ”
  &&  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z (aug + (((target * cols ) + j ) * sizeof( struct "__mpz_struct" ))) ((@Znth Z) (((target * cols ) + j )) (lcur) (0)) )
  **  (store_Z v (((@Znth Z) (((target * (n + 1 ) ) + j )) (lcur) (0)) - (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) ) )
  **  (store_Z p zp )
  **  (mpz_missing_i aug ((target * cols ) + j ) 0 (n * cols ) lcur )
  **  (store_Z prod_2 (zfactor * ((@Znth Z) (((pivot * (n + 1 ) ) + j )) (lcur) (0)) ) )
  **  (store_Z factor zfactor )
.

Definition row_elim_mod_gmp_partial_solve_wit_8 := row_elim_mod_gmp_partial_solve_wit_8_pure -> row_elim_mod_gmp_partial_solve_wit_8_aux.

Definition row_elim_mod_gmp_partial_solve_wit_9 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (0 <= ((pivot * cols ) + j ))) (PreH25 : (((pivot * cols ) + j ) < (n * cols ))) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_10 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (j >= cols)) (PreH25 : (INT_MIN <= (target * cols ))) (PreH26 : ((target * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((target * cols ) + j ))) (PreH30 : (((target * cols ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH32 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M )) (PreH34 : (mat_mod zp n cols M )) (PreH35 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_11 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_12 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (zv: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (j >= cols)) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z v zv )
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_13 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (0 <= ((pivot * cols ) + j ))) (PreH25 : (((pivot * cols ) + j ) < (n * cols ))) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_14 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (j >= cols)) (PreH25 : (INT_MIN <= (target * cols ))) (PreH26 : ((target * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((target * cols ) + j ))) (PreH30 : (((target * cols ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH32 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M )) (PreH34 : (mat_mod zp n cols M )) (PreH35 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_15 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_16 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (j >= cols)) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_17 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (0 <= ((pivot * cols ) + j ))) (PreH25 : (((pivot * cols ) + j ) < (n * cols ))) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_18 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (j >= cols)) (PreH25 : (INT_MIN <= (target * cols ))) (PreH26 : ((target * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((target * cols ) + j ))) (PreH30 : (((target * cols ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH32 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M )) (PreH34 : (mat_mod zp n cols M )) (PreH35 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_19 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_20 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (zprod: Z) (prod_2: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (j >= cols)) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  (store_Z prod_2 zprod )
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_21 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (0 <= ((pivot * cols ) + j ))) (PreH25 : (((pivot * cols ) + j ) < (n * cols ))) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_22 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (j >= cols)) (PreH24 : (j >= cols)) (PreH25 : (INT_MIN <= (target * cols ))) (PreH26 : ((target * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((target * cols ) + j ))) (PreH30 : (((target * cols ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH32 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M )) (PreH34 : (mat_mod zp n cols M )) (PreH35 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_23 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (0 <= ((pivot * cols ) + j ))) (PreH26 : (((pivot * cols ) + j ) < (n * cols ))) (PreH27 : (INT_MIN <= (target * cols ))) (PreH28 : ((target * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((target * cols ) + j ))) (PreH32 : (((target * cols ) + j ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH34 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH35 : (rep_matrix l n cols M )) (PreH36 : (mat_mod zp n cols M )) (PreH37 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_elim_mod_gmp_partial_solve_wit_24 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zfactor: Z) (n: Z) (p: Z) (aug: Z) (pivot: Z) (target: Z) (factor: Z) (lcur: (@list Z)) (prod_2: Z) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (prod_2 <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < n)) (PreH16 : (0 <= target)) (PreH17 : (target < n)) (PreH18 : (pivot <> target)) (PreH19 : (0 <= zfactor)) (PreH20 : (zfactor < zp)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (0 <= ((target * cols ) + j ))) (PreH24 : (((target * cols ) + j ) < (n * cols ))) (PreH25 : (j >= cols)) (PreH26 : (INT_MIN <= (target * cols ))) (PreH27 : ((target * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((target * cols ) + j ))) (PreH31 : (((target * cols ) + j ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((pivot * cols ) + j ))) (PreH33 : (((pivot * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_elim_prefix lcur n cols M zp pivot target zfactor j )),
  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (prod_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) < (n * cols )) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (target * cols )) ”
  &&  “ ((target * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((target * cols ) + j )) ”
  &&  “ (((target * cols ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + j )) ”
  &&  “ (((pivot * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_elim_prefix lcur n cols M zp pivot target zfactor j ) ”
  &&  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (prod_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_row_elim_mod_gmp_safety_wit_1 : row_elim_mod_gmp_safety_wit_1.
Axiom proof_of_row_elim_mod_gmp_safety_wit_2 : row_elim_mod_gmp_safety_wit_2.
Axiom proof_of_row_elim_mod_gmp_safety_wit_3 : row_elim_mod_gmp_safety_wit_3.
Axiom proof_of_row_elim_mod_gmp_safety_wit_4 : row_elim_mod_gmp_safety_wit_4.
Axiom proof_of_row_elim_mod_gmp_safety_wit_5 : row_elim_mod_gmp_safety_wit_5.
Axiom proof_of_row_elim_mod_gmp_safety_wit_6 : row_elim_mod_gmp_safety_wit_6.
Axiom proof_of_row_elim_mod_gmp_safety_wit_7 : row_elim_mod_gmp_safety_wit_7.
Axiom proof_of_row_elim_mod_gmp_safety_wit_8 : row_elim_mod_gmp_safety_wit_8.
Axiom proof_of_row_elim_mod_gmp_safety_wit_9 : row_elim_mod_gmp_safety_wit_9.
Axiom proof_of_row_elim_mod_gmp_safety_wit_10 : row_elim_mod_gmp_safety_wit_10.
Axiom proof_of_row_elim_mod_gmp_safety_wit_11 : row_elim_mod_gmp_safety_wit_11.
Axiom proof_of_row_elim_mod_gmp_safety_wit_12 : row_elim_mod_gmp_safety_wit_12.
Axiom proof_of_row_elim_mod_gmp_entail_wit_1 : row_elim_mod_gmp_entail_wit_1.
Axiom proof_of_row_elim_mod_gmp_entail_wit_2 : row_elim_mod_gmp_entail_wit_2.
Axiom proof_of_row_elim_mod_gmp_return_wit_1 : row_elim_mod_gmp_return_wit_1.
Axiom proof_of_row_elim_mod_gmp_return_wit_2 : row_elim_mod_gmp_return_wit_2.
Axiom proof_of_row_elim_mod_gmp_return_wit_3 : row_elim_mod_gmp_return_wit_3.
Axiom proof_of_row_elim_mod_gmp_return_wit_4 : row_elim_mod_gmp_return_wit_4.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_1 : row_elim_mod_gmp_partial_solve_wit_1.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_2 : row_elim_mod_gmp_partial_solve_wit_2.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_3 : row_elim_mod_gmp_partial_solve_wit_3.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_4 : row_elim_mod_gmp_partial_solve_wit_4.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_5 : row_elim_mod_gmp_partial_solve_wit_5.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_6 : row_elim_mod_gmp_partial_solve_wit_6.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_7 : row_elim_mod_gmp_partial_solve_wit_7.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_8_pure : row_elim_mod_gmp_partial_solve_wit_8_pure.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_8 : row_elim_mod_gmp_partial_solve_wit_8.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_9 : row_elim_mod_gmp_partial_solve_wit_9.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_10 : row_elim_mod_gmp_partial_solve_wit_10.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_11 : row_elim_mod_gmp_partial_solve_wit_11.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_12 : row_elim_mod_gmp_partial_solve_wit_12.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_13 : row_elim_mod_gmp_partial_solve_wit_13.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_14 : row_elim_mod_gmp_partial_solve_wit_14.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_15 : row_elim_mod_gmp_partial_solve_wit_15.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_16 : row_elim_mod_gmp_partial_solve_wit_16.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_17 : row_elim_mod_gmp_partial_solve_wit_17.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_18 : row_elim_mod_gmp_partial_solve_wit_18.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_19 : row_elim_mod_gmp_partial_solve_wit_19.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_20 : row_elim_mod_gmp_partial_solve_wit_20.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_21 : row_elim_mod_gmp_partial_solve_wit_21.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_22 : row_elim_mod_gmp_partial_solve_wit_22.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_23 : row_elim_mod_gmp_partial_solve_wit_23.
Axiom proof_of_row_elim_mod_gmp_partial_solve_wit_24 : row_elim_mod_gmp_partial_solve_wit_24.

End VC_Correct.
