From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_make_odd.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], u64)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct"], u64)%ctype
  (fun r =>
  (“ (z > 0) ”
  &&  (store_Z r z )))
  (fun r retval =>
  (EX (odd: Z) ,
  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (z = (odd * (Z.pow (2) (retval)) )) ”
  &&  (store_Z r odd )))
  F.
End mpz_make_odd.
Module mpn_scan1.
Definition default : naive_C_Rules.Spec ([ * u32; u64], u64)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (n: Z),
HoareFun ([ * u32; u64], u64)%ctype
  (fun '((_ as ptr), (_ as bit)) =>
  (“ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (bit >= 0) ”
  &&  “ ((bit ÷ 32 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_scan1_target l bit ) ”
  &&  (UIntArray.full ptr n l )))
  (fun '((_ as ptr), (_ as bit)) retval =>
  (“ (mpn_scan1_result l bit retval ) ”
  &&  “ ((retval ÷ 32 ) < n) ”
  &&  (UIntArray.full ptr n l )))
  F.
End mpn_scan1.
Module mpn_common_scan.
Definition found : naive_C_Rules.Spec ([u32; i32;  * u32; i32; u32], u64)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (n: Z),
ALL (pos: Z),
HoareFun ([u32; i32;  * u32; i32; u32], u64)%ctype
  (fun '((_ as limb), ((_ as i), ((_ as up), ((_ as un), (_ as ux))))) =>
  (“ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  (UIntArray.full up n l )))
  (fun '((_ as limb), ((_ as i), ((_ as up), ((_ as un), (_ as ux))))) retval =>
  (“ (mpn_common_scan_result l limb i un ux pos retval ) ”
  &&  (UIntArray.full up n l )))
  F.
End mpn_common_scan.
Module mpz_tdiv_q_2exp.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype
  (fun '((_ as r), ((_ as u), (_ as cnt))) =>
  (“ (r = u) ”
  &&  “ (cnt >= 0) ”
  &&  “ ((cnt ÷ 32 ) <= INT_MAX) ”
  &&  (store_Z r z )))
  (fun '((_ as r), ((_ as u), (_ as cnt))) (_ : unit) =>
  (“ (r = u) ”
  &&  (store_Z r (Z.quot (z) ((Z.pow (2) (cnt)))) )))
  F.
End mpz_tdiv_q_2exp.
Module gmp_ctz.
Definition default : naive_C_Rules.Spec ([u32], u32)%ctype :=
  fun F =>
HoareFun ([u32], u32)%ctype
  (fun x =>
  (“ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp))
  (fun x retval =>
  (EX (odd: Z) ,
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (x = (odd * (Z.pow (2) (retval)) )) ”
  &&  emp))
  F.
End gmp_ctz.
End Specs.

Module FnPtrSpec.
Module mpz_make_odd.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_make_odd" ) ) Specs.mpz_make_odd.default.
End mpz_make_odd.
Module mpn_scan1.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_scan1" ) ) Specs.mpn_scan1.default.
End mpn_scan1.
Module mpn_common_scan.
Definition found : Assertion :=
  func_ptr_spec ( &( "mpn_common_scan" ) ) Specs.mpn_common_scan.found.
End mpn_common_scan.
Module mpz_tdiv_q_2exp.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_q_2exp" ) ) Specs.mpz_tdiv_q_2exp.eq.
End mpz_tdiv_q_2exp.
Module gmp_ctz.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_ctz" ) ) Specs.gmp_ctz.default.
End gmp_ctz.
End FnPtrSpec.

(*----- Function mpn_common_scan -----*)

Definition mpn_common_scan_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (n >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (mpn_common_scan_target l limb i un ux pos )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_common_scan_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (n >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (mpn_common_scan_target l limb i un ux pos )) (PreH6 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH7 : (i < i_2)) (PreH8 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_common_scan_safety_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition mpn_common_scan_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition mpn_common_scan_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_common_scan_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_common_scan_safety_wit_5 :=
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i_2 + 1 )) ”
).

Definition mpn_common_scan_safety_wit_5_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((i_2 + 1 ) <= INT_MAX) ”
.

Definition mpn_common_scan_safety_wit_5_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ ((INT_MIN) <= (i_2 + 1 )) ”
.

Definition mpn_common_scan_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_common_scan_safety_wit_7 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (i_2 = un)) (PreH2 : (limb_2 = 0)) (PreH3 : (i_2 <> un)) (PreH4 : (i < i_2)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb_2 (i_2 - 1 ) un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ False ”
.

Definition mpn_common_scan_safety_wit_8 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full up n l )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_common_scan_safety_wit_9 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb_2 = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH12 : (i < i_2)) (PreH13 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "cnt" ) )) # UInt  |-> cnt)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (UIntArray.full up n l )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_common_scan_entail_wit_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (n >= 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (mpn_common_scan_target l limb i un ux pos )),
  (UIntArray.full up n l )
|--
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  (UIntArray.full up n l )
.

Definition mpn_common_scan_entail_wit_2_1 :=
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  (UIntArray.full up n l )
|--
  “ (limb = 0) ”
  &&  “ ((i + 1 ) <> un) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb ((i + 1 ) - 1 ) un ux pos ) ”
  &&  (UIntArray.full up n l )
) \/
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  TT && emp 
|--
  “ (mpn_common_scan_target l 0 ((i + 1 ) - 1 ) un ux pos ) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <> un) ”
  &&  emp
).

Definition mpn_common_scan_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  (mpn_common_scan_target l 0 ((i + 1 ) - 1 ) un ux pos )
.

Definition mpn_common_scan_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((i + 1 ) < n)
.

Definition mpn_common_scan_entail_wit_2_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  (0 <= (i + 1 ))
.

Definition mpn_common_scan_entail_wit_2_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z)  (PreH1 : (limb = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((i + 1 ) <> un)
.

Definition mpn_common_scan_entail_wit_2_2 :=
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  (UIntArray.full up n l )
|--
  “ (limb_2 = 0) ”
  &&  “ ((i_2 + 1 ) <> un) ”
  &&  “ (i < (i_2 + 1 )) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb_2 ((i_2 + 1 ) - 1 ) un ux pos ) ”
  &&  (UIntArray.full up n l )
) \/
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  TT && emp 
|--
  “ (mpn_common_scan_target l 0 ((i_2 + 1 ) - 1 ) un ux pos ) ”
  &&  “ ((i_2 + 1 ) < n) ”
  &&  “ (0 <= (i_2 + 1 )) ”
  &&  “ ((i_2 + 1 ) <> un) ”
  &&  emp
).

Definition mpn_common_scan_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  (mpn_common_scan_target l 0 ((i_2 + 1 ) - 1 ) un ux pos )
.

Definition mpn_common_scan_entail_wit_2_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((i_2 + 1 ) < n)
.

Definition mpn_common_scan_entail_wit_2_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  (0 <= (i_2 + 1 ))
.

Definition mpn_common_scan_entail_wit_2_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 = 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((i_2 + 1 ) <> un)
.

Definition mpn_common_scan_entail_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (i_2 <> un)) (PreH2 : (limb_2 = 0)) (PreH3 : (i_2 <> un)) (PreH4 : (i < i_2)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb_2 (i_2 - 1 ) un ux pos )),
  (UIntArray.full up n l )
|--
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l (Z.lxor ux (Znth i_2 l 0)) i_2 un ux pos ) ”
  &&  “ (i < i_2) ”
  &&  “ ((Z.lxor ux (Znth i_2 l 0)) = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0))))) ”
  &&  (UIntArray.full up n l )
) \/
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (i_2 <> un)) (PreH2 : (limb_2 = 0)) (PreH3 : (i_2 <> un)) (PreH4 : (i < i_2)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb_2 (i_2 - 1 ) un ux pos )),
  TT && emp 
|--
  “ ((Z.lxor ux (Znth i_2 l 0)) = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0))))) ”
  &&  “ (mpn_common_scan_target l (Z.lxor ux (Znth i_2 l 0)) i_2 un ux pos ) ”
  &&  emp
).

Definition mpn_common_scan_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (i_2 <> un)) (PreH2 : (limb_2 = 0)) (PreH3 : (i_2 <> un)) (PreH4 : (i < i_2)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb_2 (i_2 - 1 ) un ux pos )),
  ((Z.lxor ux (Znth i_2 l 0)) = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))
.

Definition mpn_common_scan_entail_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (i_2 <> un)) (PreH2 : (limb_2 = 0)) (PreH3 : (i_2 <> un)) (PreH4 : (i < i_2)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb_2 (i_2 - 1 ) un ux pos )),
  (mpn_common_scan_target l (Z.lxor ux (Znth i_2 l 0)) i_2 un ux pos )
.

Definition mpn_common_scan_entail_wit_4 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (n >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (list_within_bound UINT_MOD l )) (PreH5 : (mpn_common_scan_target l limb i un ux pos )) (PreH6 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH7 : (i < i_2)) (PreH8 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  (UIntArray.full up n l )
|--
  (“ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  (UIntArray.full up n l ))
  ||
  (EX (i_3: Z)  (limb_3: Z) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb_3 i_3 un ux pos ) ”
  &&  “ (i < i_3) ”
  &&  “ (limb_3 = (gmp_scan_limb (ux) (((@Znth Z) (i_3) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i_3)
  **  ((( &( "limb" ) )) # UInt  |-> limb_3)
  **  (UIntArray.full up n l ))
.

Definition mpn_common_scan_entail_wit_5_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (retval: Z) (odd: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb = (odd * (Z.pow (2) (retval)) ))) (PreH6 : (limb <> 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb i un ux pos )),
  (UIntArray.full up n l )
|--
  EX (odd_2: Z) ,
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ (limb = (odd_2 * (Z.pow (2) (retval)) )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  (UIntArray.full up n l )
.

Definition mpn_common_scan_entail_wit_5_2 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z) (retval: Z) (odd: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb_2 = (odd * (Z.pow (2) (retval)) ))) (PreH6 : (limb_2 <> 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH13 : (i < i_2)) (PreH14 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  (UIntArray.full up n l )
|--
  (EX (odd_2: Z) ,
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ (limb = (odd_2 * (Z.pow (2) (retval)) )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full up n l ))
  ||
  (EX (odd_2: Z)  (limb_3: Z)  (i_3: Z) ,
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ (limb_3 = (odd_2 * (Z.pow (2) (retval)) )) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb_3 i_3 un ux pos ) ”
  &&  “ (i < i_3) ”
  &&  “ (limb_3 = (gmp_scan_limb (ux) (((@Znth Z) (i_3) (l) (0))))) ”
  &&  ((( &( "limb" ) )) # UInt  |-> limb_3)
  **  ((( &( "i" ) )) # Int  |-> i_3)
  **  (UIntArray.full up n l ))
.

Definition mpn_common_scan_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )),
  (UIntArray.full up n l )
|--
  “ (mpn_common_scan_result l limb i un ux pos (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i) (64)) * 32 )) (64)) + cnt )) (64)) ) ”
  &&  (UIntArray.full up n l )
) \/
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )),
  TT && emp 
|--
  “ (mpn_common_scan_result l limb i un ux pos (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i) (64)) * 32 )) (64)) + cnt )) (64)) ) ”
  &&  emp
).

Definition mpn_common_scan_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )),
  (mpn_common_scan_result l limb i un ux pos (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i) (64)) * 32 )) (64)) + cnt )) (64)) )
.

Definition mpn_common_scan_return_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb_2 = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH12 : (i < i_2)) (PreH13 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  (UIntArray.full up n l )
|--
  “ (mpn_common_scan_result l limb i un ux pos (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i_2) (64)) * 32 )) (64)) + cnt )) (64)) ) ”
  &&  (UIntArray.full up n l )
) \/
(
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb_2 = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH12 : (i < i_2)) (PreH13 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  TT && emp 
|--
  “ (mpn_common_scan_result l limb i un ux pos (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i_2) (64)) * 32 )) (64)) + cnt )) (64)) ) ”
  &&  emp
).

Definition mpn_common_scan_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (un: Z) (ux: Z) (odd: Z) (cnt: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (limb_2 = (odd * (Z.pow (2) (cnt)) ))) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (n >= 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l limb i un ux pos )) (PreH11 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH12 : (i < i_2)) (PreH13 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  (mpn_common_scan_result l limb i un ux pos (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i_2) (64)) * 32 )) (64)) + cnt )) (64)) )
.

Definition mpn_common_scan_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (limb_2: Z) (i_2: Z)  (PreH1 : (i_2 <> un)) (PreH2 : (limb_2 = 0)) (PreH3 : (i_2 <> un)) (PreH4 : (i < i_2)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (mpn_common_scan_target l limb i un ux pos )) (PreH12 : (mpn_common_scan_target l limb_2 (i_2 - 1 ) un ux pos )),
  (UIntArray.full up n l )
|--
  “ (i_2 <> un) ”
  &&  “ (limb_2 = 0) ”
  &&  “ (i_2 <> un) ”
  &&  “ (i < i_2) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb_2 (i_2 - 1 ) un ux pos ) ”
  &&  (((up + (i_2 * sizeof(UINT)))) # UInt  |-> (Znth i_2 l 0))
  **  (UIntArray.missing_i up i_2 0 n l )
.

Definition mpn_common_scan_partial_solve_wit_2_pure :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb <> 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "limb" ) )) # UInt  |-> limb)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ (limb <= UINT_MAX) ”
  &&  “ (0 < limb) ”
.

Definition mpn_common_scan_partial_solve_wit_2_aux :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z)  (PreH1 : (limb <> 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb i un ux pos )),
  (UIntArray.full up n l )
|--
  “ (0 < limb) ”
  &&  “ (limb <= UINT_MAX) ”
  &&  “ (limb <> 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  (UIntArray.full up n l )
.

Definition mpn_common_scan_partial_solve_wit_2 := mpn_common_scan_partial_solve_wit_2_pure -> mpn_common_scan_partial_solve_wit_2_aux.

Definition mpn_common_scan_partial_solve_wit_3_pure :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 <> 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "ux" ) )) # UInt  |-> ux)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "limb" ) )) # UInt  |-> limb_2)
  **  ((( &( "cnt" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
|--
  “ (limb_2 <= UINT_MAX) ”
  &&  “ (0 < limb_2) ”
.

Definition mpn_common_scan_partial_solve_wit_3_aux :=
forall (l: (@list Z)) (n: Z) (pos: Z) (limb: Z) (i: Z) (up: Z) (un: Z) (ux: Z) (i_2: Z) (limb_2: Z)  (PreH1 : (limb_2 <> 0)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (n >= 0)) (PreH4 : (n <= INT_MAX)) (PreH5 : (list_within_bound UINT_MOD l )) (PreH6 : (mpn_common_scan_target l limb i un ux pos )) (PreH7 : (mpn_common_scan_target l limb_2 i_2 un ux pos )) (PreH8 : (i < i_2)) (PreH9 : (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0)))))),
  (UIntArray.full up n l )
|--
  “ (0 < limb_2) ”
  &&  “ (limb_2 <= UINT_MAX) ”
  &&  “ (limb_2 <> 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  “ (mpn_common_scan_target l limb_2 i_2 un ux pos ) ”
  &&  “ (i < i_2) ”
  &&  “ (limb_2 = (gmp_scan_limb (ux) (((@Znth Z) (i_2) (l) (0))))) ”
  &&  (UIntArray.full up n l )
.

Definition mpn_common_scan_partial_solve_wit_3 := mpn_common_scan_partial_solve_wit_3_pure -> mpn_common_scan_partial_solve_wit_3_aux.

(*----- Function mpn_scan1 -----*)

Definition mpn_scan1_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (bit >= 0)) (PreH4 : ((bit ÷ 32 ) < n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (mpn_scan1_target l bit )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  (UIntArray.full ptr n l )
|--
  “ (32 <> 0) ”
.

Definition mpn_scan1_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (bit >= 0)) (PreH4 : ((bit ÷ 32 ) < n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (mpn_scan1_target l bit )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  (UIntArray.full ptr n l )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_scan1_safety_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((bit % ( 32 ) ) <= 31) ”
  &&  “ (0 <= (bit % ( 32 ) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((bit % ( 32 ) ) <= 31) ”
  &&  “ (0 <= (bit % ( 32 ) )) ”
).

Definition mpn_scan1_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((bit % ( 32 ) ) <= 31) ”
.

Definition mpn_scan1_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= (bit % ( 32 ) )) ”
.

Definition mpn_scan1_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (32 <> 0) ”
.

Definition mpn_scan1_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (UINT_MAX <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= UINT_MAX) ”
.

Definition mpn_scan1_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_scan1_safety_wit_7 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_scan1_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (bit >= 0)) (PreH4 : ((bit ÷ 32 ) < n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (mpn_scan1_target l bit )),
  (UIntArray.full ptr n l )
|--
  EX (pos: Z) ,
  “ ((signed_last_nbits ((bit ÷ 32 )) (32)) = (bit ÷ 32 )) ”
  &&  “ (0 <= (signed_last_nbits ((bit ÷ 32 )) (32))) ”
  &&  “ ((signed_last_nbits ((bit ÷ 32 )) (32)) < n) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (bit >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l (Z.land ((@Znth Z) ((signed_last_nbits ((bit ÷ 32 )) (32))) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) (signed_last_nbits ((bit ÷ 32 )) (32)) (signed_last_nbits ((bit ÷ 32 )) (32)) 0 pos ) ”
  &&  (UIntArray.full ptr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (bit: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (bit >= 0)) (PreH4 : ((bit ÷ 32 ) < n)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )) (PreH7 : (mpn_scan1_target l bit )),
  TT && emp 
|--
  EX (pos: Z) ,
  “ ((signed_last_nbits ((bit ÷ 32 )) (32)) = (bit ÷ 32 )) ”
  &&  “ (0 <= (signed_last_nbits ((bit ÷ 32 )) (32))) ”
  &&  “ ((signed_last_nbits ((bit ÷ 32 )) (32)) < ((@Zlength Z) (l))) ”
  &&  “ (mpn_common_scan_target l (Z.land ((@Znth Z) ((signed_last_nbits ((bit ÷ 32 )) (32))) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) (signed_last_nbits ((bit ÷ 32 )) (32)) (signed_last_nbits ((bit ÷ 32 )) (32)) 0 pos ) ”
  &&  emp
).

Definition mpn_scan1_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z) (retval: Z)  (PreH1 : (mpn_common_scan_result l (Z.land (Znth i l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) i i 0 pos retval )) (PreH2 : (i = (bit ÷ 32 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
|--
  “ (mpn_scan1_result l bit retval ) ”
  &&  “ ((retval ÷ 32 ) < n) ”
  &&  (UIntArray.full ptr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (i: Z) (retval: Z)  (PreH1 : (mpn_common_scan_result l (Z.land (Znth i l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) i i 0 pos retval )) (PreH2 : (i = (bit ÷ 32 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  TT && emp 
|--
  “ ((retval ÷ 32 ) < n) ”
  &&  “ (mpn_scan1_result l bit retval ) ”
  &&  emp
).

Definition mpn_scan1_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (i: Z) (retval: Z)  (PreH1 : (mpn_common_scan_result l (Z.land (Znth i l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) i i 0 pos retval )) (PreH2 : (i = (bit ÷ 32 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  ((retval ÷ 32 ) < n)
.

Definition mpn_scan1_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (bit: Z) (pos: Z) (i: Z) (retval: Z)  (PreH1 : (mpn_common_scan_result l (Z.land (Znth i l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) i i 0 pos retval )) (PreH2 : (i = (bit ÷ 32 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n > 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= 0)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (mpn_scan1_result l bit retval )
.

Definition mpn_scan1_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
|--
  “ (i = (bit ÷ 32 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (bit >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos ) ”
  &&  (((ptr + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i ptr i 0 n l )
.

Definition mpn_scan1_partial_solve_wit_2_pure :=
(
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (mpn_common_scan_target l (Z.land (Znth (bit ÷ 32 ) l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) (bit ÷ 32 ) (bit ÷ 32 ) 0 pos ) ”
) \/
(
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (bit <= UINT64_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (i = (bit ÷ 32 ))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (n > 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (bit >= 0)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (mpn_common_scan_target l (Z.land (Znth (bit ÷ 32 ) l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) (bit ÷ 32 ) (bit ÷ 32 ) 0 pos ) ”
).

Definition mpn_scan1_partial_solve_wit_2_pure_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (bit <= UINT64_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (i = (bit ÷ 32 ))) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (n > 0)) (PreH8 : (n <= INT_MAX)) (PreH9 : (bit >= 0)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((( &( "bit" ) )) # UInt64  |-> bit)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (mpn_common_scan_target l (Z.land (Znth (bit ÷ 32 ) l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) (bit ÷ 32 ) (bit ÷ 32 ) 0 pos ) ”
.

Definition mpn_scan1_partial_solve_wit_2_aux :=
forall (l: (@list Z)) (n: Z) (ptr: Z) (bit: Z) (pos: Z) (i: Z)  (PreH1 : (i = (bit ÷ 32 ))) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (n > 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : (bit >= 0)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (list_within_bound UINT_MOD l )) (PreH9 : (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos )),
  (UIntArray.full ptr n l )
|--
  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l (Z.land (Znth i l 0) (unsigned_last_nbits ((Z.shiftl UINT_MAX (bit % ( 32 ) ))) (32))) i i 0 pos ) ”
  &&  “ (i = (bit ÷ 32 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (bit >= 0) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l (Z.land ((@Znth Z) (i) (l) (0)) (unsigned_last_nbits ((UINT_MAX * (Z.pow (2) ((bit % ( 32 ) ))) )) (32))) i i 0 pos ) ”
  &&  (UIntArray.full ptr n l )
.

Definition mpn_scan1_partial_solve_wit_2 := mpn_scan1_partial_solve_wit_2_pure -> mpn_scan1_partial_solve_wit_2_aux.

(*----- Function mpz_make_odd -----*)

Definition mpz_make_odd_safety_wit_1 :=
forall (z: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z))  (PreH1 : (z > 0)) (PreH2 : (size > 0)) (PreH3 : (size <= cap)) (PreH4 : (cap >= 0)) (PreH5 : (((@Zlength Z) (l)) = size)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : ((last (l) (1)) >= 1)) (PreH9 : (same_sign z size )) (PreH10 : (mpn_scan1_target l 0 )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "shift" ) )) # UInt64  |->_)
  **  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_make_odd_entail_wit_1 :=
(
forall (z: Z) (r: Z)  (PreH1 : (z > 0)),
  (store_Z r z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z)  (l: (@list Z)) ,
  “ (z > 0) ”
  &&  “ (size > 0) ”
  &&  “ (size <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (((@Zlength Z) (l)) = size) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = z) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (same_sign z size ) ”
  &&  “ (mpn_scan1_target l 0 ) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
) \/
(
forall (z: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign z size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (z > 0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
|--
  EX (l: (@list Z)) ,
  “ (size = ((@Zlength Z) (l))) ”
  &&  “ (z > 0) ”
  &&  “ (((@Zlength Z) (l)) > 0) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = z) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (same_sign z ((@Zlength Z) (l)) ) ”
  &&  “ (mpn_scan1_target l 0 ) ”
  &&  (UIntArray.full ptr ((@Zlength Z) (l)) l )
  **  (UIntArray.undef_seg ptr ((@Zlength Z) (l)) cap )
).

Definition mpz_make_odd_entail_wit_2 :=
(
forall (z: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (retval: Z)  (PreH1 : (mpn_scan1_result l 0 retval )) (PreH2 : ((retval ÷ 32 ) < size)) (PreH3 : (z > 0)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_target l 0 )),
  (UIntArray.full ptr size l )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.undef_seg ptr size cap )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z)  (l_2: (@list Z)) ,
  “ (z > 0) ”
  &&  “ (retval >= 0) ”
  &&  “ ((retval ÷ 32 ) < size_2) ”
  &&  “ (size_2 > 0) ”
  &&  “ (size_2 <= cap_2) ”
  &&  “ (cap_2 >= 0) ”
  &&  “ (((@Zlength Z) (l_2)) = size_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_2)) = z) ”
  &&  “ (list_within_bound UINT_MOD l_2 ) ”
  &&  “ ((last (l_2) (1)) >= 1) ”
  &&  “ (same_sign z size_2 ) ”
  &&  “ (mpn_scan1_result l_2 0 retval ) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (UIntArray.full ptr_2 size_2 l_2 )
  **  (UIntArray.undef_seg ptr_2 size_2 cap_2 )
) \/
(
forall (z: Z) (size: Z) (cap: Z) (l: (@list Z)) (retval: Z)  (PreH1 : (mpn_scan1_result l 0 retval )) (PreH2 : ((retval ÷ 32 ) < size)) (PreH3 : (z > 0)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_target l 0 )),
  TT && emp 
|--
  “ (retval >= 0) ”
  &&  emp
).

Definition mpz_make_odd_entail_wit_2_split_goal_1 :=
forall (z: Z) (size: Z) (cap: Z) (l: (@list Z)) (retval: Z)  (PreH1 : (mpn_scan1_result l 0 retval )) (PreH2 : ((retval ÷ 32 ) < size)) (PreH3 : (z > 0)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_target l 0 )),
  (retval >= 0)
.

Definition mpz_make_odd_entail_wit_3 :=
(
forall (z: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  EX (odd: Z) ,
  “ (odd = (Z.quot (z) ((Z.pow (2) (shift))))) ”
  &&  “ (0 <= shift) ”
  &&  “ ((shift ÷ 32 ) <= INT_MAX) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (z = (odd * (Z.pow (2) (shift)) )) ”
  &&  (store_Z r z )
) \/
(
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ (z = ((Z.quot (z) ((Z.pow (2) (shift)))) * (Z.pow (2) (shift)) )) ”
  &&  “ (((Z.quot (z) ((Z.pow (2) (shift)))) % ( 2 ) ) = 1) ”
  &&  “ ((Z.quot (z) ((Z.pow (2) (shift)))) > 0) ”
  &&  “ ((shift ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
).

Definition mpz_make_odd_entail_wit_3_split_goal_1 :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ (z = ((Z.quot (z) ((Z.pow (2) (shift)))) * (Z.pow (2) (shift)) )) ”
.

Definition mpz_make_odd_entail_wit_3_split_goal_2 :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ (((Z.quot (z) ((Z.pow (2) (shift)))) % ( 2 ) ) = 1) ”
.

Definition mpz_make_odd_entail_wit_3_split_goal_3 :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ ((Z.quot (z) ((Z.pow (2) (shift)))) > 0) ”
.

Definition mpz_make_odd_entail_wit_3_split_goal_4 :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ ((shift ÷ 32 ) <= INT_MAX) ”
.

Definition mpz_make_odd_entail_wit_3_split_goal_5 :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ ((Zabs (size)) <= cap) ”
.

Definition mpz_make_odd_entail_wit_3_split_goal_spatial :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z)) (shift: Z)  (PreH1 : (z > 0)) (PreH2 : (shift >= 0)) (PreH3 : ((shift ÷ 32 ) < size)) (PreH4 : (size > 0)) (PreH5 : (size <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (((@Zlength Z) (l)) = size)) (PreH8 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH9 : (list_within_bound UINT_MOD l )) (PreH10 : ((last (l) (1)) >= 1)) (PreH11 : (same_sign z size )) (PreH12 : (mpn_scan1_result l 0 shift )),
  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
.

Definition mpz_make_odd_entail_wit_4 :=
forall (z: Z) (r: Z) (odd: Z) (shift: Z)  (PreH1 : (r = r)) (PreH2 : (odd = (Z.quot (z) ((Z.pow (2) (shift)))))) (PreH3 : (0 <= shift)) (PreH4 : ((shift ÷ 32 ) <= INT_MAX)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (z = (odd * (Z.pow (2) (shift)) ))),
  (store_Z r (Z.quot (z) ((Z.pow (2) (shift)))) )
|--
  “ (odd = (Z.quot (z) ((Z.pow (2) (shift))))) ”
  &&  “ (0 <= shift) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (z = (odd * (Z.pow (2) (shift)) )) ”
  &&  (store_Z r odd )
.

Definition mpz_make_odd_return_wit_1 :=
forall (z: Z) (r: Z) (odd: Z) (shift: Z)  (PreH1 : (odd = (Z.quot (z) ((Z.pow (2) (shift)))))) (PreH2 : (0 <= shift)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : (z = (odd * (Z.pow (2) (shift)) ))),
  (store_Z r odd )
|--
  EX (odd_2: Z) ,
  “ (0 <= shift) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ (z = (odd_2 * (Z.pow (2) (shift)) )) ”
  &&  (store_Z r odd_2 )
.

Definition mpz_make_odd_partial_solve_wit_1_pure :=
forall (z: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z))  (PreH1 : (z > 0)) (PreH2 : (size > 0)) (PreH3 : (size <= cap)) (PreH4 : (cap >= 0)) (PreH5 : (((@Zlength Z) (l)) = size)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : ((last (l) (1)) >= 1)) (PreH9 : (same_sign z size )) (PreH10 : (mpn_scan1_target l 0 )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "shift" ) )) # UInt64  |->_)
  **  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ (size <= INT_MAX) ”
.

Definition mpz_make_odd_partial_solve_wit_1_aux :=
forall (z: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (l: (@list Z))  (PreH1 : (z > 0)) (PreH2 : (size > 0)) (PreH3 : (size <= cap)) (PreH4 : (cap >= 0)) (PreH5 : (((@Zlength Z) (l)) = size)) (PreH6 : ((list_to_Z (UINT_MOD) (l)) = z)) (PreH7 : (list_within_bound UINT_MOD l )) (PreH8 : ((last (l) (1)) >= 1)) (PreH9 : (same_sign z size )) (PreH10 : (mpn_scan1_target l 0 )),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.full ptr size l )
  **  (UIntArray.undef_seg ptr size cap )
|--
  “ (size > 0) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (0 >= 0) ”
  &&  “ ((0 ÷ 32 ) < size) ”
  &&  “ (((@Zlength Z) (l)) = size) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_scan1_target l 0 ) ”
  &&  “ (z > 0) ”
  &&  “ (size > 0) ”
  &&  “ (size <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (((@Zlength Z) (l)) = size) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = z) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (same_sign z size ) ”
  &&  “ (mpn_scan1_target l 0 ) ”
  &&  (UIntArray.full ptr size l )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.undef_seg ptr size cap )
.

Definition mpz_make_odd_partial_solve_wit_1 := mpz_make_odd_partial_solve_wit_1_pure -> mpz_make_odd_partial_solve_wit_1_aux.

Definition mpz_make_odd_partial_solve_wit_2 :=
forall (z: Z) (r: Z) (odd: Z) (shift: Z)  (PreH1 : (odd = (Z.quot (z) ((Z.pow (2) (shift)))))) (PreH2 : (0 <= shift)) (PreH3 : ((shift ÷ 32 ) <= INT_MAX)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : (z = (odd * (Z.pow (2) (shift)) ))),
  (store_Z r z )
|--
  “ (r = r) ”
  &&  “ (shift >= 0) ”
  &&  “ ((shift ÷ 32 ) <= INT_MAX) ”
  &&  “ (odd = (Z.quot (z) ((Z.pow (2) (shift))))) ”
  &&  “ (0 <= shift) ”
  &&  “ ((shift ÷ 32 ) <= INT_MAX) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (z = (odd * (Z.pow (2) (shift)) )) ”
  &&  (store_Z r z )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_common_scan_safety_wit_1 : mpn_common_scan_safety_wit_1.
Axiom proof_of_mpn_common_scan_safety_wit_2 : mpn_common_scan_safety_wit_2.
Axiom proof_of_mpn_common_scan_safety_wit_3 : mpn_common_scan_safety_wit_3.
Axiom proof_of_mpn_common_scan_safety_wit_4 : mpn_common_scan_safety_wit_4.
Axiom proof_of_mpn_common_scan_safety_wit_5 : mpn_common_scan_safety_wit_5.
Axiom proof_of_mpn_common_scan_safety_wit_6 : mpn_common_scan_safety_wit_6.
Axiom proof_of_mpn_common_scan_safety_wit_7 : mpn_common_scan_safety_wit_7.
Axiom proof_of_mpn_common_scan_safety_wit_8 : mpn_common_scan_safety_wit_8.
Axiom proof_of_mpn_common_scan_safety_wit_9 : mpn_common_scan_safety_wit_9.
Axiom proof_of_mpn_common_scan_entail_wit_1 : mpn_common_scan_entail_wit_1.
Axiom proof_of_mpn_common_scan_entail_wit_2_1 : mpn_common_scan_entail_wit_2_1.
Axiom proof_of_mpn_common_scan_entail_wit_2_2 : mpn_common_scan_entail_wit_2_2.
Axiom proof_of_mpn_common_scan_entail_wit_3 : mpn_common_scan_entail_wit_3.
Axiom proof_of_mpn_common_scan_entail_wit_4 : mpn_common_scan_entail_wit_4.
Axiom proof_of_mpn_common_scan_entail_wit_5_1 : mpn_common_scan_entail_wit_5_1.
Axiom proof_of_mpn_common_scan_entail_wit_5_2 : mpn_common_scan_entail_wit_5_2.
Axiom proof_of_mpn_common_scan_return_wit_1 : mpn_common_scan_return_wit_1.
Axiom proof_of_mpn_common_scan_return_wit_2 : mpn_common_scan_return_wit_2.
Axiom proof_of_mpn_common_scan_partial_solve_wit_1 : mpn_common_scan_partial_solve_wit_1.
Axiom proof_of_mpn_common_scan_partial_solve_wit_2_pure : mpn_common_scan_partial_solve_wit_2_pure.
Axiom proof_of_mpn_common_scan_partial_solve_wit_2 : mpn_common_scan_partial_solve_wit_2.
Axiom proof_of_mpn_common_scan_partial_solve_wit_3_pure : mpn_common_scan_partial_solve_wit_3_pure.
Axiom proof_of_mpn_common_scan_partial_solve_wit_3 : mpn_common_scan_partial_solve_wit_3.
Axiom proof_of_mpn_scan1_safety_wit_1 : mpn_scan1_safety_wit_1.
Axiom proof_of_mpn_scan1_safety_wit_2 : mpn_scan1_safety_wit_2.
Axiom proof_of_mpn_scan1_safety_wit_3 : mpn_scan1_safety_wit_3.
Axiom proof_of_mpn_scan1_safety_wit_4 : mpn_scan1_safety_wit_4.
Axiom proof_of_mpn_scan1_safety_wit_5 : mpn_scan1_safety_wit_5.
Axiom proof_of_mpn_scan1_safety_wit_6 : mpn_scan1_safety_wit_6.
Axiom proof_of_mpn_scan1_safety_wit_7 : mpn_scan1_safety_wit_7.
Axiom proof_of_mpn_scan1_entail_wit_1 : mpn_scan1_entail_wit_1.
Axiom proof_of_mpn_scan1_return_wit_1 : mpn_scan1_return_wit_1.
Axiom proof_of_mpn_scan1_partial_solve_wit_1 : mpn_scan1_partial_solve_wit_1.
Axiom proof_of_mpn_scan1_partial_solve_wit_2_pure : mpn_scan1_partial_solve_wit_2_pure.
Axiom proof_of_mpn_scan1_partial_solve_wit_2 : mpn_scan1_partial_solve_wit_2.
Axiom proof_of_mpz_make_odd_safety_wit_1 : mpz_make_odd_safety_wit_1.
Axiom proof_of_mpz_make_odd_entail_wit_1 : mpz_make_odd_entail_wit_1.
Axiom proof_of_mpz_make_odd_entail_wit_2 : mpz_make_odd_entail_wit_2.
Axiom proof_of_mpz_make_odd_entail_wit_3 : mpz_make_odd_entail_wit_3.
Axiom proof_of_mpz_make_odd_entail_wit_4 : mpz_make_odd_entail_wit_4.
Axiom proof_of_mpz_make_odd_return_wit_1 : mpz_make_odd_return_wit_1.
Axiom proof_of_mpz_make_odd_partial_solve_wit_1_pure : mpz_make_odd_partial_solve_wit_1_pure.
Axiom proof_of_mpz_make_odd_partial_solve_wit_1 : mpz_make_odd_partial_solve_wit_1.
Axiom proof_of_mpz_make_odd_partial_solve_wit_2 : mpz_make_odd_partial_solve_wit_2.

End VC_Correct.
