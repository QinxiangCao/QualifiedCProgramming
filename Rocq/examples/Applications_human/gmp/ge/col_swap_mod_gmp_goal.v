From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module col_swap_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as c1), (_ as c2))))) =>
  (“ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as c1), (_ as c2))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End col_swap_mod_gmp.
Module mpz_set.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop z )
  **  (store_Z op z )))
  F.
End mpz_set.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End mpz_clear.
Module mpz_init.
Definition abs : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End mpz_init.
Module free_mpz_struct.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End malloc_mpz_struct.
End Specs.

Module FnPtrSpec.
Module col_swap_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "col_swap_mod_gmp" ) ) Specs.col_swap_mod_gmp.low_level_spec.
End col_swap_mod_gmp.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpz_init.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End mpz_init.
Module free_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End malloc_mpz_struct.
End FnPtrSpec.

(*----- Function col_swap_mod_gmp -----*)

Definition col_swap_mod_gmp_safety_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH6 : (0 <= c1)) (PreH7 : (c1 < n)) (PreH8 : (0 <= c2)) (PreH9 : (c2 < n)) (PreH10 : (rep_matrix l n (n + 1 ) M )) (PreH11 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition col_swap_mod_gmp_safety_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH6 : (0 <= c1)) (PreH7 : (c1 < n)) (PreH8 : (0 <= c2)) (PreH9 : (c2 < n)) (PreH10 : (rep_matrix l n (n + 1 ) M )) (PreH11 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition col_swap_mod_gmp_safety_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH6 : (0 <= c1)) (PreH7 : (c1 < n)) (PreH8 : (0 <= c2)) (PreH9 : (c2 < n)) (PreH10 : (rep_matrix l n (n + 1 ) M )) (PreH11 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition col_swap_mod_gmp_safety_wit_4 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (0 <= ((i * cols ) + c2 ))) (PreH19 : (((i * cols ) + c2 ) < (n * cols ))) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition col_swap_mod_gmp_safety_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (i >= n)) (PreH19 : (INT_MIN <= (i * cols ))) (PreH20 : ((i * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH22 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH24 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition col_swap_mod_gmp_safety_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (i >= n)) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition col_swap_mod_gmp_safety_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((( &( "idx1" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * cols ) + c1 )) ”
.

Definition col_swap_mod_gmp_safety_wit_8 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((( &( "idx1" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((i * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * cols )) ”
.

Definition col_swap_mod_gmp_safety_wit_9 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((( &( "idx2" ) )) # Int  |->_)
  **  ((( &( "idx1" ) )) # Int  |-> ((i * cols ) + c1 ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * cols ) + c2 )) ”
.

Definition col_swap_mod_gmp_safety_wit_10 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((( &( "idx2" ) )) # Int  |->_)
  **  ((( &( "idx1" ) )) # Int  |-> ((i * cols ) + c1 ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((i * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * cols )) ”
.

Definition col_swap_mod_gmp_safety_wit_11 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (lmid: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (idx1: Z) (idx2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (tmp1 <> 0)) (PreH3 : (tmp2 <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (0 <= (n * cols ))) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (0 <= c1)) (PreH11 : (c1 < n)) (PreH12 : (0 <= c2)) (PreH13 : (c2 < n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (idx1 = ((i * cols ) + c1 ))) (PreH17 : (idx2 = ((i * cols ) + c2 ))) (PreH18 : (0 <= idx1)) (PreH19 : (idx1 < (n * cols ))) (PreH20 : (0 <= idx2)) (PreH21 : (idx2 < (n * cols ))) (PreH22 : (INT_MIN <= (i * cols ))) (PreH23 : ((i * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= idx1)) (PreH25 : (idx1 <= INT_MAX)) (PreH26 : (INT_MIN <= idx2)) (PreH27 : (idx2 <= INT_MAX)) (PreH28 : (lmid = ((@replace_Znth Z) (idx1) (((@Znth Z) (idx2) (lcur) (0))) (lcur)))) (PreH29 : (rep_matrix l n cols M )) (PreH30 : (mat_mod zp n cols M )) (PreH31 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx2) (((@Znth Z) (((i * cols ) + c1 )) (lcur) (0))) (lmid)) )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "idx1" ) )) # Int  |-> idx1)
  **  ((( &( "idx2" ) )) # Int  |-> idx2)
  **  (store_Z tmp2 ((@Znth Z) (idx2) (lcur) (0)) )
  **  (store_Z p zp )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition col_swap_mod_gmp_safety_wit_12 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (lmid: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (idx1: Z) (idx2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (tmp1 <> 0)) (PreH3 : (tmp2 <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (0 <= (n * cols ))) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (0 <= c1)) (PreH11 : (c1 < n)) (PreH12 : (0 <= c2)) (PreH13 : (c2 < n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (idx1 = ((i * cols ) + c1 ))) (PreH17 : (idx2 = ((i * cols ) + c2 ))) (PreH18 : (0 <= idx1)) (PreH19 : (idx1 < (n * cols ))) (PreH20 : (0 <= idx2)) (PreH21 : (idx2 < (n * cols ))) (PreH22 : (INT_MIN <= (i * cols ))) (PreH23 : ((i * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= idx1)) (PreH25 : (idx1 <= INT_MAX)) (PreH26 : (INT_MIN <= idx2)) (PreH27 : (idx2 <= INT_MAX)) (PreH28 : (lmid = ((@replace_Znth Z) (idx1) (((@Znth Z) (idx2) (lcur) (0))) (lcur)))) (PreH29 : (rep_matrix l n cols M )) (PreH30 : (mat_mod zp n cols M )) (PreH31 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx2) (((@Znth Z) (((i * cols ) + c1 )) (lcur) (0))) (lmid)) )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "idx1" ) )) # Int  |-> idx1)
  **  ((( &( "idx2" ) )) # Int  |-> idx2)
  **  (store_Z tmp2 ((@Znth Z) (idx2) (lcur) (0)) )
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition col_swap_mod_gmp_entail_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * (n + 1 ) ))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (0 <= c1)) (PreH9 : (c1 < n)) (PreH10 : (0 <= c2)) (PreH11 : (c2 < n)) (PreH12 : (rep_matrix l n (n + 1 ) M )) (PreH13 : (mat_mod zp n (n + 1 ) M )),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  EX (lcur: (@list Z))  (ztmp1: Z)  (ztmp2: Z) ,
  “ (aug <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((0 * (n + 1 ) ) + c1 )) ”
  &&  “ (((0 * (n + 1 ) ) + c1 ) < (n * (n + 1 ) )) ”
  &&  “ (0 <= ((0 * (n + 1 ) ) + c2 )) ”
  &&  “ (((0 * (n + 1 ) ) + c2 ) < (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= (0 * (n + 1 ) )) ”
  &&  “ ((0 * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * (n + 1 ) ) + c1 )) ”
  &&  “ (((0 * (n + 1 ) ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * (n + 1 ) ) + c2 )) ”
  &&  “ (((0 * (n + 1 ) ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  “ (col_swap_prefix lcur n (n + 1 ) M c1 c2 0 ) ”
  &&  (store_Z retval ztmp1 )
  **  (store_Z retval_2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (aug: Z) (c1: Z) (c2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * (n + 1 ) ))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (0 <= c1)) (PreH9 : (c1 < n)) (PreH10 : (0 <= c2)) (PreH11 : (c2 < n)) (PreH12 : (rep_matrix l n (n + 1 ) M )) (PreH13 : (mat_mod zp n (n + 1 ) M )),
  TT && emp 
|--
  “ (col_swap_prefix l n (n + 1 ) M c1 c2 0 ) ”
  &&  emp
).

Definition col_swap_mod_gmp_entail_wit_1_split_goal_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (aug: Z) (c1: Z) (c2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * (n + 1 ) ))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (0 <= c1)) (PreH9 : (c1 < n)) (PreH10 : (0 <= c2)) (PreH11 : (c2 < n)) (PreH12 : (rep_matrix l n (n + 1 ) M )) (PreH13 : (mat_mod zp n (n + 1 ) M )),
  (col_swap_prefix l n (n + 1 ) M c1 c2 0 )
.

Definition col_swap_mod_gmp_entail_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((i * cols ) + c1 )) (((@Znth Z) (((i * (n + 1 ) ) + c2 )) (lcur) (0))) (lcur)) )
  **  (store_Z tmp2 ((@Znth Z) (((i * (n + 1 ) ) + c2 )) (lcur) (0)) )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (store_Z p zp )
|--
  EX (lcur_2: (@list Z))  (lmid: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((i * cols ) + c1 ) = ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c2 ) = ((i * cols ) + c2 )) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (lmid = ((@replace_Znth Z) (((i * cols ) + c1 )) (((@Znth Z) (((i * cols ) + c2 )) (lcur_2) (0))) (lcur_2))) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur_2 n cols M c1 c2 i ) ”
  &&  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur_2) (0)) )
  **  (store_Z tmp2 ((@Znth Z) (((i * cols ) + c2 )) (lcur_2) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lmid )
.

Definition col_swap_mod_gmp_entail_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (lmid: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (idx1: Z) (idx2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (tmp1 <> 0)) (PreH3 : (tmp2 <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (0 <= (n * cols ))) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (0 <= c1)) (PreH11 : (c1 < n)) (PreH12 : (0 <= c2)) (PreH13 : (c2 < n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (idx1 = ((i * cols ) + c1 ))) (PreH17 : (idx2 = ((i * cols ) + c2 ))) (PreH18 : (0 <= idx1)) (PreH19 : (idx1 < (n * cols ))) (PreH20 : (0 <= idx2)) (PreH21 : (idx2 < (n * cols ))) (PreH22 : (INT_MIN <= (i * cols ))) (PreH23 : ((i * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= idx1)) (PreH25 : (idx1 <= INT_MAX)) (PreH26 : (INT_MIN <= idx2)) (PreH27 : (idx2 <= INT_MAX)) (PreH28 : (lmid = ((@replace_Znth Z) (idx1) (((@Znth Z) (idx2) (lcur) (0))) (lcur)))) (PreH29 : (rep_matrix l n cols M )) (PreH30 : (mat_mod zp n cols M )) (PreH31 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx2) (((@Znth Z) (((i * cols ) + c1 )) (lcur) (0))) (lmid)) )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (store_Z tmp2 ((@Znth Z) (idx2) (lcur) (0)) )
  **  (store_Z p zp )
|--
  (EX (lcur_2: (@list Z))  (ztmp1: Z)  (ztmp2: Z) ,
  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + c2 )) ”
  &&  “ ((((i + 1 ) * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c1 )) ”
  &&  “ ((((i + 1 ) * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c2 )) ”
  &&  “ ((((i + 1 ) * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur_2 n cols M c1 c2 (i + 1 ) ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (ztmp1: Z)  (ztmp2: Z) ,
  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c1 )) ”
  &&  “ ((((i + 1 ) * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c2 )) ”
  &&  “ ((((i + 1 ) * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur_2 n cols M c1 c2 (i + 1 ) ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (ztmp1: Z)  (ztmp2: Z) ,
  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + c1 )) ”
  &&  “ ((((i + 1 ) * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + c2 )) ”
  &&  “ ((((i + 1 ) * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c1 )) ”
  &&  “ ((((i + 1 ) * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c2 )) ”
  &&  “ ((((i + 1 ) * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur_2 n cols M c1 c2 (i + 1 ) ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (ztmp1: Z)  (ztmp2: Z) ,
  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + c1 )) ”
  &&  “ ((((i + 1 ) * cols ) + c1 ) < (n * cols )) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c1 )) ”
  &&  “ ((((i + 1 ) * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + c2 )) ”
  &&  “ ((((i + 1 ) * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur_2 n cols M c1 c2 (i + 1 ) ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur_2 ))
.

Definition col_swap_mod_gmp_return_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (0 <= ((i * cols ) + c2 ))) (PreH19 : (((i * cols ) + c2 ) < (n * cols ))) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (0 <= ((i * cols ) + c2 ))) (PreH19 : (((i * cols ) + c2 ) < (n * cols ))) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition col_swap_mod_gmp_return_wit_2 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (i >= n)) (PreH19 : (INT_MIN <= (i * cols ))) (PreH20 : ((i * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH22 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH24 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (i >= n)) (PreH19 : (INT_MIN <= (i * cols ))) (PreH20 : ((i * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH22 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH24 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition col_swap_mod_gmp_return_wit_3 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition col_swap_mod_gmp_return_wit_4 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (i >= n)) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (i >= n)) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition col_swap_mod_gmp_partial_solve_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH6 : (0 <= c1)) (PreH7 : (c1 < n)) (PreH8 : (0 <= c2)) (PreH9 : (c2 < n)) (PreH10 : (rep_matrix l n (n + 1 ) M )) (PreH11 : (mat_mod zp n (n + 1 ) M )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition col_swap_mod_gmp_partial_solve_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (0 <= (n * (n + 1 ) ))) (PreH6 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH7 : (0 <= c1)) (PreH8 : (c1 < n)) (PreH9 : (0 <= c2)) (PreH10 : (c2 < n)) (PreH11 : (rep_matrix l n (n + 1 ) M )) (PreH12 : (mat_mod zp n (n + 1 ) M )),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition col_swap_mod_gmp_partial_solve_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (0 <= (n * (n + 1 ) ))) (PreH6 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH7 : (0 <= c1)) (PreH8 : (c1 < n)) (PreH9 : (0 <= c2)) (PreH10 : (c2 < n)) (PreH11 : (rep_matrix l n (n + 1 ) M )) (PreH12 : (mat_mod zp n (n + 1 ) M )),
  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition col_swap_mod_gmp_partial_solve_wit_4 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * (n + 1 ) ))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (0 <= c1)) (PreH9 : (c1 < n)) (PreH10 : (0 <= c2)) (PreH11 : (c2 < n)) (PreH12 : (rep_matrix l n (n + 1 ) M )) (PreH13 : (mat_mod zp n (n + 1 ) M )),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition col_swap_mod_gmp_partial_solve_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z (aug + (((i * cols ) + c1 ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (mpz_missing_i aug ((i * cols ) + c1 ) 0 (n * cols ) lcur )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
.

Definition col_swap_mod_gmp_partial_solve_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
|--
  “ (i < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp2 ztmp2 )
  **  (store_Z (aug + (((i * cols ) + c2 ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + c2 )) (lcur) (0)) )
  **  (mpz_missing_i aug ((i * cols ) + c2 ) 0 (n * cols ) lcur )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (store_Z p zp )
.

Definition col_swap_mod_gmp_partial_solve_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z tmp2 ((@Znth Z) (((i * cols ) + c2 )) (lcur) (0)) )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (store_Z p zp )
|--
  “ (i < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z (aug + (((i * cols ) + c1 ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (store_Z tmp2 ((@Znth Z) (((i * (n + 1 ) ) + c2 )) (lcur) (0)) )
  **  (mpz_missing_i aug ((i * cols ) + c1 ) 0 (n * cols ) lcur )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (store_Z p zp )
.

Definition col_swap_mod_gmp_partial_solve_wit_8 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (lmid: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (idx1: Z) (idx2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (tmp1 <> 0)) (PreH3 : (tmp2 <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (0 <= (n * cols ))) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (0 <= c1)) (PreH11 : (c1 < n)) (PreH12 : (0 <= c2)) (PreH13 : (c2 < n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (idx1 = ((i * cols ) + c1 ))) (PreH17 : (idx2 = ((i * cols ) + c2 ))) (PreH18 : (0 <= idx1)) (PreH19 : (idx1 < (n * cols ))) (PreH20 : (0 <= idx2)) (PreH21 : (idx2 < (n * cols ))) (PreH22 : (INT_MIN <= (i * cols ))) (PreH23 : ((i * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= idx1)) (PreH25 : (idx1 <= INT_MAX)) (PreH26 : (INT_MIN <= idx2)) (PreH27 : (idx2 <= INT_MAX)) (PreH28 : (lmid = ((@replace_Znth Z) (idx1) (((@Znth Z) (idx2) (lcur) (0))) (lcur)))) (PreH29 : (rep_matrix l n cols M )) (PreH30 : (mat_mod zp n cols M )) (PreH31 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ((@Znth Z) (idx1) (lcur) (0)) )
  **  (store_Z tmp2 ((@Znth Z) (idx2) (lcur) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lmid )
|--
  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (idx1 = ((i * cols ) + c1 )) ”
  &&  “ (idx2 = ((i * cols ) + c2 )) ”
  &&  “ (0 <= idx1) ”
  &&  “ (idx1 < (n * cols )) ”
  &&  “ (0 <= idx2) ”
  &&  “ (idx2 < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= idx1) ”
  &&  “ (idx1 <= INT_MAX) ”
  &&  “ (INT_MIN <= idx2) ”
  &&  “ (idx2 <= INT_MAX) ”
  &&  “ (lmid = ((@replace_Znth Z) (idx1) (((@Znth Z) (idx2) (lcur) (0))) (lcur))) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z (aug + (idx2 * sizeof( "__mpz_struct" ))) ((@Znth Z) (idx2) (lmid) (0)) )
  **  (store_Z tmp1 ((@Znth Z) (((i * cols ) + c1 )) (lcur) (0)) )
  **  (mpz_missing_i aug idx2 0 (n * cols ) lmid )
  **  (store_Z tmp2 ((@Znth Z) (idx2) (lcur) (0)) )
  **  (store_Z p zp )
.

Definition col_swap_mod_gmp_partial_solve_wit_9 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (0 <= ((i * cols ) + c2 ))) (PreH19 : (((i * cols ) + c2 ) < (n * cols ))) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp2 ztmp2 )
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_10 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (i >= n)) (PreH19 : (INT_MIN <= (i * cols ))) (PreH20 : ((i * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH22 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH24 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp2 ztmp2 )
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_11 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp2 ztmp2 )
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_12 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (ztmp2: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (i >= n)) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z tmp2 ztmp2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp2 ztmp2 )
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_13 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (0 <= ((i * cols ) + c2 ))) (PreH19 : (((i * cols ) + c2 ) < (n * cols ))) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_14 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (i >= n)) (PreH19 : (INT_MIN <= (i * cols ))) (PreH20 : ((i * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH22 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH24 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_15 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_16 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (i >= n)) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_17 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (0 <= ((i * cols ) + c2 ))) (PreH19 : (((i * cols ) + c2 ) < (n * cols ))) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_18 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (i >= n)) (PreH19 : (INT_MIN <= (i * cols ))) (PreH20 : ((i * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH22 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH24 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_19 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_20 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (ztmp1: Z) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (i >= n)) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  (store_Z tmp1 ztmp1 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_21 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (0 <= ((i * cols ) + c2 ))) (PreH19 : (((i * cols ) + c2 ) < (n * cols ))) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_22 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i >= n)) (PreH18 : (i >= n)) (PreH19 : (INT_MIN <= (i * cols ))) (PreH20 : ((i * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH22 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH24 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_23 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + c2 ))) (PreH20 : (((i * cols ) + c2 ) < (n * cols ))) (PreH21 : (INT_MIN <= (i * cols ))) (PreH22 : ((i * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH24 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH26 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M )) (PreH28 : (mat_mod zp n cols M )) (PreH29 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition col_swap_mod_gmp_partial_solve_wit_24 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (c1: Z) (c2: Z) (lcur: (@list Z)) (tmp1: Z) (tmp2: Z) (cols: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (tmp1 <> 0)) (PreH4 : (tmp2 <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= c1)) (PreH12 : (c1 < n)) (PreH13 : (0 <= c2)) (PreH14 : (c2 < n)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= ((i * cols ) + c1 ))) (PreH18 : (((i * cols ) + c1 ) < (n * cols ))) (PreH19 : (i >= n)) (PreH20 : (INT_MIN <= (i * cols ))) (PreH21 : ((i * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((i * cols ) + c1 ))) (PreH23 : (((i * cols ) + c1 ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + c2 ))) (PreH25 : (((i * cols ) + c2 ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (col_swap_prefix lcur n cols M c1 c2 i )),
  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (i >= n) ”
  &&  “ (aug <> 0) ”
  &&  “ (tmp1 <> 0) ”
  &&  “ (tmp2 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) < (n * cols )) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c1 )) ”
  &&  “ (((i * cols ) + c1 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + c2 )) ”
  &&  “ (((i * cols ) + c2 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (col_swap_prefix lcur n cols M c1 c2 i ) ”
  &&  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_col_swap_mod_gmp_safety_wit_1 : col_swap_mod_gmp_safety_wit_1.
Axiom proof_of_col_swap_mod_gmp_safety_wit_2 : col_swap_mod_gmp_safety_wit_2.
Axiom proof_of_col_swap_mod_gmp_safety_wit_3 : col_swap_mod_gmp_safety_wit_3.
Axiom proof_of_col_swap_mod_gmp_safety_wit_4 : col_swap_mod_gmp_safety_wit_4.
Axiom proof_of_col_swap_mod_gmp_safety_wit_5 : col_swap_mod_gmp_safety_wit_5.
Axiom proof_of_col_swap_mod_gmp_safety_wit_6 : col_swap_mod_gmp_safety_wit_6.
Axiom proof_of_col_swap_mod_gmp_safety_wit_7 : col_swap_mod_gmp_safety_wit_7.
Axiom proof_of_col_swap_mod_gmp_safety_wit_8 : col_swap_mod_gmp_safety_wit_8.
Axiom proof_of_col_swap_mod_gmp_safety_wit_9 : col_swap_mod_gmp_safety_wit_9.
Axiom proof_of_col_swap_mod_gmp_safety_wit_10 : col_swap_mod_gmp_safety_wit_10.
Axiom proof_of_col_swap_mod_gmp_safety_wit_11 : col_swap_mod_gmp_safety_wit_11.
Axiom proof_of_col_swap_mod_gmp_safety_wit_12 : col_swap_mod_gmp_safety_wit_12.
Axiom proof_of_col_swap_mod_gmp_entail_wit_1 : col_swap_mod_gmp_entail_wit_1.
Axiom proof_of_col_swap_mod_gmp_entail_wit_2 : col_swap_mod_gmp_entail_wit_2.
Axiom proof_of_col_swap_mod_gmp_entail_wit_3 : col_swap_mod_gmp_entail_wit_3.
Axiom proof_of_col_swap_mod_gmp_return_wit_1 : col_swap_mod_gmp_return_wit_1.
Axiom proof_of_col_swap_mod_gmp_return_wit_2 : col_swap_mod_gmp_return_wit_2.
Axiom proof_of_col_swap_mod_gmp_return_wit_3 : col_swap_mod_gmp_return_wit_3.
Axiom proof_of_col_swap_mod_gmp_return_wit_4 : col_swap_mod_gmp_return_wit_4.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_1 : col_swap_mod_gmp_partial_solve_wit_1.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_2 : col_swap_mod_gmp_partial_solve_wit_2.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_3 : col_swap_mod_gmp_partial_solve_wit_3.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_4 : col_swap_mod_gmp_partial_solve_wit_4.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_5 : col_swap_mod_gmp_partial_solve_wit_5.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_6 : col_swap_mod_gmp_partial_solve_wit_6.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_7 : col_swap_mod_gmp_partial_solve_wit_7.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_8 : col_swap_mod_gmp_partial_solve_wit_8.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_9 : col_swap_mod_gmp_partial_solve_wit_9.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_10 : col_swap_mod_gmp_partial_solve_wit_10.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_11 : col_swap_mod_gmp_partial_solve_wit_11.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_12 : col_swap_mod_gmp_partial_solve_wit_12.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_13 : col_swap_mod_gmp_partial_solve_wit_13.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_14 : col_swap_mod_gmp_partial_solve_wit_14.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_15 : col_swap_mod_gmp_partial_solve_wit_15.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_16 : col_swap_mod_gmp_partial_solve_wit_16.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_17 : col_swap_mod_gmp_partial_solve_wit_17.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_18 : col_swap_mod_gmp_partial_solve_wit_18.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_19 : col_swap_mod_gmp_partial_solve_wit_19.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_20 : col_swap_mod_gmp_partial_solve_wit_20.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_21 : col_swap_mod_gmp_partial_solve_wit_21.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_22 : col_swap_mod_gmp_partial_solve_wit_22.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_23 : col_swap_mod_gmp_partial_solve_wit_23.
Axiom proof_of_col_swap_mod_gmp_partial_solve_wit_24 : col_swap_mod_gmp_partial_solve_wit_24.

End VC_Correct.
