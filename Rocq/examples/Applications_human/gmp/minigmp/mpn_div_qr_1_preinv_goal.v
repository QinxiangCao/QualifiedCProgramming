From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_1_preinv_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_1_preinv_c_program_spec.
Import mpn_div_qr_1_preinv_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpn_div_qr_1_preinv -----*)

Definition mpn_div_qr_1_preinv_safety_wit_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (0 < d_orig)) (PreH4 : (0 <= shift_orig)) (PreH5 : (shift_orig < 32)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |->_)
  **  ((( &( "tn" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (0 < d_orig)) (PreH4 : (0 <= shift_orig)) (PreH5 : (shift_orig < 32)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 <> 0)) (PreH19 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |->_)
  **  ((( &( "tn" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_3 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (0 < d_orig)) (PreH4 : (0 <= shift_orig)) (PreH5 : (shift_orig < 32)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_4 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (0 < d_orig)) (PreH4 : (0 <= shift_orig)) (PreH5 : (shift_orig < 32)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 <> 0)) (PreH19 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_5 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (0 < d_orig)) (PreH4 : (0 <= shift_orig)) (PreH5 : (shift_orig < 32)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 <> 0)) (PreH19 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_6 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (0 < d_orig)) (PreH4 : (0 <= shift_orig)) (PreH5 : (shift_orig < 32)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_7 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig > 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 <> 0)) (PreH20 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_8 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig > 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_9 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (shift_orig > 0)) (PreH3 : (nn0 > 0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (list_within_bound UINT_MOD l_np )) (PreH20 : (qp0 <> 0)) (PreH21 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_10 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (shift_orig > 0)) (PreH3 : (nn0 > 0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (list_within_bound UINT_MOD l_np )) (PreH20 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_11 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 <> 0)) (PreH20 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_12 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |->_)
  **  ((( &( "di" ) )) # UInt  |->_)
  **  ((( &( "r" ) )) # UInt  |->_)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_13 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tp: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 = 0)) (PreH22 : (tp <> np0)) (PreH23 : (tn = nn0)),
  (UIntArray.full tp nn0 l_out )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> tp)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> retval)
|--
  “ ((nn0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn0 - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_14 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tp: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 = 0)) (PreH22 : (tp <> np0)) (PreH23 : (tn = nn0)),
  (UIntArray.full tp nn0 l_out )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> tp)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_15 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 <> 0)) (PreH22 : (qp0 <> np0)) (PreH23 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_out )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> qp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> retval)
|--
  “ ((nn0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn0 - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_16 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 <> 0)) (PreH22 : (qp0 <> np0)) (PreH23 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_out )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> qp0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_17 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 <> 0)) (PreH20 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> 0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ ((nn0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn0 - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_18 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 <> 0)) (PreH20 : (qp0 <> np0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> 0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_19 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> 0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ ((nn0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn0 - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_20 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "r" ) )) # UInt  |-> 0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "tp" ) )) # Ptr  |-> 0)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_21 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : ((-1) <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r)) (PreH28 : (r < d1_orig)) (PreH29 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH30 : (shift_orig > 0)) (PreH31 : (qp0 = 0)) (PreH32 : (np = tp)) (PreH33 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_22 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : ((-1) <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r)) (PreH28 : (r < d1_orig)) (PreH29 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH30 : (shift_orig > 0)) (PreH31 : (qp0 <> 0)) (PreH32 : (np = qp0)) (PreH33 : (tp = qp0)) (PreH34 : (tn = 0)) (PreH35 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_23 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : ((-1) <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r)) (PreH28 : (r < d1_orig)) (PreH29 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH30 : (shift_orig = 0)) (PreH31 : (carry = 0)) (PreH32 : (l_cur = l_np)) (PreH33 : (np = np0)) (PreH34 : (tp = 0)) (PreH35 : (tn = 0)) (PreH36 : (qp0 <> 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_24 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : ((-1) <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r)) (PreH28 : (r < d1_orig)) (PreH29 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH30 : (shift_orig = 0)) (PreH31 : (carry = 0)) (PreH32 : (l_cur = l_np)) (PreH33 : (np = np0)) (PreH34 : (tp = 0)) (PreH35 : (tn = 0)) (PreH36 : (qp0 = 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np nn0 l_cur )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_25 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (qv: Z) (rv: Z)  (PreH1 : (0 <= qv)) (PreH2 : (qv <= UINT_MAX)) (PreH3 : (0 <= rv)) (PreH4 : (rv < d1_orig)) (PreH5 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH6 : (nn >= 0)) (PreH7 : (0 < d_orig)) (PreH8 : (0 <= shift_orig)) (PreH9 : (shift_orig < 32)) (PreH10 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH11 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH13 : (d1_orig <= UINT_MAX)) (PreH14 : (0 <= d0_orig)) (PreH15 : (d0_orig <= UINT_MAX)) (PreH16 : (0 <= di_orig)) (PreH17 : (di_orig <= UINT_MAX)) (PreH18 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH19 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH20 : ((-1) <= nn)) (PreH21 : (nn < nn0)) (PreH22 : (nn0 > 0)) (PreH23 : (nn0 <= INT_MAX)) (PreH24 : (((@Zlength Z) (l_np)) = nn0)) (PreH25 : (((@Zlength Z) (l_cur)) = nn0)) (PreH26 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH27 : (list_within_bound UINT_MOD l_np )) (PreH28 : (list_within_bound UINT_MOD l_cur )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH31 : (0 <= carry)) (PreH32 : (carry <= UINT_MAX)) (PreH33 : (0 <= r)) (PreH34 : (r < d1_orig)) (PreH35 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH36 : (shift_orig > 0)) (PreH37 : (qp0 = 0)) (PreH38 : (np = tp)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_26 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (0 <= qv)) (PreH2 : (qv <= UINT_MAX)) (PreH3 : (0 <= rv)) (PreH4 : (rv < d1_orig)) (PreH5 : (((r * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))) (PreH6 : (nn >= 0)) (PreH7 : (0 < d_orig)) (PreH8 : (0 <= shift_orig)) (PreH9 : (shift_orig < 32)) (PreH10 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH11 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH13 : (d1_orig <= UINT_MAX)) (PreH14 : (0 <= d0_orig)) (PreH15 : (d0_orig <= UINT_MAX)) (PreH16 : (0 <= di_orig)) (PreH17 : (di_orig <= UINT_MAX)) (PreH18 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH19 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH20 : ((-1) <= nn)) (PreH21 : (nn < nn0)) (PreH22 : (nn0 > 0)) (PreH23 : (nn0 <= INT_MAX)) (PreH24 : (((@Zlength Z) (l_np)) = nn0)) (PreH25 : (((@Zlength Z) (l_cur)) = nn0)) (PreH26 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH27 : (list_within_bound UINT_MOD l_np )) (PreH28 : (list_within_bound UINT_MOD l_cur )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH31 : (0 <= carry)) (PreH32 : (carry <= UINT_MAX)) (PreH33 : (0 <= r)) (PreH34 : (r < d1_orig)) (PreH35 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH36 : (shift_orig > 0)) (PreH37 : (qp0 <> 0)) (PreH38 : (np = qp0)) (PreH39 : (tp = qp0)) (PreH40 : (tn = 0)) (PreH41 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_27 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (0 <= qv)) (PreH2 : (qv <= UINT_MAX)) (PreH3 : (0 <= rv)) (PreH4 : (rv < d1_orig)) (PreH5 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH6 : (nn >= 0)) (PreH7 : (0 < d_orig)) (PreH8 : (0 <= shift_orig)) (PreH9 : (shift_orig < 32)) (PreH10 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH11 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH13 : (d1_orig <= UINT_MAX)) (PreH14 : (0 <= d0_orig)) (PreH15 : (d0_orig <= UINT_MAX)) (PreH16 : (0 <= di_orig)) (PreH17 : (di_orig <= UINT_MAX)) (PreH18 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH19 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH20 : ((-1) <= nn)) (PreH21 : (nn < nn0)) (PreH22 : (nn0 > 0)) (PreH23 : (nn0 <= INT_MAX)) (PreH24 : (((@Zlength Z) (l_np)) = nn0)) (PreH25 : (((@Zlength Z) (l_cur)) = nn0)) (PreH26 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH27 : (list_within_bound UINT_MOD l_np )) (PreH28 : (list_within_bound UINT_MOD l_cur )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH31 : (0 <= carry)) (PreH32 : (carry <= UINT_MAX)) (PreH33 : (0 <= r)) (PreH34 : (r < d1_orig)) (PreH35 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH36 : (shift_orig = 0)) (PreH37 : (carry = 0)) (PreH38 : (l_cur = l_np)) (PreH39 : (np = np0)) (PreH40 : (tp = 0)) (PreH41 : (tn = 0)) (PreH42 : (qp0 <> 0)),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_28 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (0 <= qv)) (PreH2 : (qv <= UINT_MAX)) (PreH3 : (0 <= rv)) (PreH4 : (rv < d1_orig)) (PreH5 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH6 : (nn >= 0)) (PreH7 : (0 < d_orig)) (PreH8 : (0 <= shift_orig)) (PreH9 : (shift_orig < 32)) (PreH10 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH11 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH13 : (d1_orig <= UINT_MAX)) (PreH14 : (0 <= d0_orig)) (PreH15 : (d0_orig <= UINT_MAX)) (PreH16 : (0 <= di_orig)) (PreH17 : (di_orig <= UINT_MAX)) (PreH18 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH19 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH20 : ((-1) <= nn)) (PreH21 : (nn < nn0)) (PreH22 : (nn0 > 0)) (PreH23 : (nn0 <= INT_MAX)) (PreH24 : (((@Zlength Z) (l_np)) = nn0)) (PreH25 : (((@Zlength Z) (l_cur)) = nn0)) (PreH26 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH27 : (list_within_bound UINT_MOD l_np )) (PreH28 : (list_within_bound UINT_MOD l_cur )) (PreH29 : (list_within_bound UINT_MOD l_done )) (PreH30 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH31 : (0 <= carry)) (PreH32 : (carry <= UINT_MAX)) (PreH33 : (0 <= r)) (PreH34 : (r < d1_orig)) (PreH35 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH36 : (shift_orig = 0)) (PreH37 : (carry = 0)) (PreH38 : (l_cur = l_np)) (PreH39 : (np = np0)) (PreH40 : (tp = 0)) (PreH41 : (tn = 0)) (PreH42 : (qp0 = 0)),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_29 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 = 0)) (PreH39 : (np = tp)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_30 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 <> 0)) (PreH39 : (np = qp0)) (PreH40 : (tp = qp0)) (PreH41 : (tn = 0)) (PreH42 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_31 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig = 0)) (PreH38 : (carry = 0)) (PreH39 : (l_cur = l_np)) (PreH40 : (np = np0)) (PreH41 : (tp = 0)) (PreH42 : (tn = 0)) (PreH43 : (qp0 <> 0)),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_32 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig = 0)) (PreH38 : (carry = 0)) (PreH39 : (l_cur = l_np)) (PreH40 : (np = np0)) (PreH41 : (tp = 0)) (PreH42 : (tn = 0)) (PreH43 : (qp0 = 0)),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_33 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig > 0)) (PreH36 : (np = qp0)) (PreH37 : (tp = qp0)) (PreH38 : (tn = 0)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH40 : (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.full qp0 (nn + 1 ) ((@replace_Znth Z) (nn) (qv) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((nn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_34 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig > 0)) (PreH36 : (np = qp0)) (PreH37 : (tp = qp0)) (PreH38 : (tn = 0)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH40 : (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.full qp0 (nn + 1 ) ((@replace_Znth Z) (nn) (qv) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_35 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig = 0)) (PreH36 : (carry = 0)) (PreH37 : (l_cur = l_np)) (PreH38 : (np = np0)) (PreH39 : (tp = 0)) (PreH40 : (tn = 0)) (PreH41 : (((r_old * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.undef_seg qp0 0 nn )
  **  (((qp0 + (nn * sizeof(UINT)))) # UInt  |-> qv)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((nn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_36 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig = 0)) (PreH36 : (carry = 0)) (PreH37 : (l_cur = l_np)) (PreH38 : (np = np0)) (PreH39 : (tp = 0)) (PreH40 : (tn = 0)) (PreH41 : (((r_old * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.undef_seg qp0 0 nn )
  **  (((qp0 + (nn * sizeof(UINT)))) # UInt  |-> qv)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_37 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 = 0)) (PreH39 : (np = tp)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((nn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_38 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 = 0)) (PreH39 : (np = tp)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_39 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig = 0)) (PreH38 : (carry = 0)) (PreH39 : (l_cur = l_np)) (PreH40 : (np = np0)) (PreH41 : (tp = 0)) (PreH42 : (tn = 0)) (PreH43 : (qp0 = 0)),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((nn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nn - 1 )) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_40 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig = 0)) (PreH38 : (carry = 0)) (PreH39 : (l_cur = l_np)) (PreH40 : (np = np0)) (PreH41 : (tp = 0)) (PreH42 : (tn = 0)) (PreH43 : (qp0 = 0)),
  ((( &( "q" ) )) # UInt  |-> qv)
  **  ((( &( "r" ) )) # UInt  |-> rv)
  **  (UIntArray.full np nn0 l_cur )
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_41 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (tmp_val: Z) (tmp_len: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 = 0)) (PreH29 : (np = tp)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (0 <= tmp_len)) (PreH32 : (tmp_len <= nn0)) (PreH33 : (nn0 = 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_42 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 <> 0)) (PreH29 : (tn = 0)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (tn <> 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> qp0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_43 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 <> 0)) (PreH34 : (tn <> 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_44 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 = 0)) (PreH34 : (tn <> 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ False ”
.

Definition mpn_div_qr_1_preinv_safety_wit_45 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (tmp_len: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 = 0)) (PreH29 : (np = tp)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (0 <= tmp_len)) (PreH32 : (tmp_len <= nn0)) (PreH33 : (nn0 <> 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (shift_orig <= 31) ”
  &&  “ (0 <= shift_orig) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_46 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 <> 0)) (PreH29 : (tn = 0)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (tn = 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> qp0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (shift_orig <= 31) ”
  &&  “ (0 <= shift_orig) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_47 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 <> 0)) (PreH34 : (tn = 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (shift_orig <= 31) ”
  &&  “ (0 <= shift_orig) ”
.

Definition mpn_div_qr_1_preinv_safety_wit_48 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 = 0)) (PreH34 : (tn = 0)),
  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (shift_orig <= 31) ”
  &&  “ (0 <= shift_orig) ”
.

Definition mpn_div_qr_1_preinv_entail_wit_1_1 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (inv: Z)  (PreH1 : (qp0 = qp)) (PreH2 : (np0 = np)) (PreH3 : (nn0 = nn)) (PreH4 : (inv0 = inv)) (PreH5 : (nn > 0)) (PreH6 : (nn <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (qp <> 0)) (PreH10 : (qp <> np)),
  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (UIntArray.undef_full qp nn )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig )
|--
  EX (shift_orig: Z)  (d1_orig: Z)  (d0_orig: Z)  (di_orig: Z) ,
  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (qp0 <> np0) ”
  &&  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (inv: Z)  (PreH1 : (qp0 = qp)) (PreH2 : (np0 = np)) (PreH3 : (nn0 = nn)) (PreH4 : (inv0 = inv)) (PreH5 : (nn > 0)) (PreH6 : (nn <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (qp <> 0)) (PreH10 : (qp <> np)),
  (UIntArray.undef_full qp nn )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig )
|--
  EX (shift_orig: Z)  (d0_orig: Z)  (di_orig: Z)  (x: Z) ,
  “ (inv = inv0) ”
  &&  “ (nn = nn0) ”
  &&  “ (np = np0) ”
  &&  “ (qp = qp0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (qp0 <> np0) ”
  &&  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |-> x)
  **  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> (d_orig * (Z.pow (2) (shift_orig)) ))
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
).

Definition mpn_div_qr_1_preinv_entail_wit_1_2 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (inv: Z)  (PreH1 : (qp0 = qp)) (PreH2 : (np0 = np)) (PreH3 : (nn0 = nn)) (PreH4 : (inv0 = inv)) (PreH5 : (nn > 0)) (PreH6 : (nn <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (qp = 0)),
  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig )
|--
  EX (shift_orig: Z)  (d1_orig: Z)  (d0_orig: Z)  (di_orig: Z) ,
  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 = 0) ”
  &&  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np" ) )) # Ptr  |-> np0)
  **  ((( &( "nn" ) )) # Int  |-> nn0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (inv: Z)  (PreH1 : (qp0 = qp)) (PreH2 : (np0 = np)) (PreH3 : (nn0 = nn)) (PreH4 : (inv0 = inv)) (PreH5 : (nn > 0)) (PreH6 : (nn <= INT_MAX)) (PreH7 : (((@Zlength Z) (l_np)) = nn)) (PreH8 : (list_within_bound UINT_MOD l_np )) (PreH9 : (qp = 0)),
  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig )
|--
  EX (shift_orig: Z)  (d0_orig: Z)  (di_orig: Z)  (x: Z) ,
  “ (inv = inv0) ”
  &&  “ (nn = nn0) ”
  &&  “ (np = np0) ”
  &&  “ (qp = qp0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 = 0) ”
  &&  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |-> x)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> (d_orig * (Z.pow (2) (shift_orig)) ))
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
).

Definition mpn_div_qr_1_preinv_entail_wit_2_1 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (retval: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (shift_orig > 0)) (PreH3 : (nn0 > 0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (list_within_bound UINT_MOD l_np )) (PreH20 : (qp0 = 0)),
  (UIntArray.undef_full retval nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
|--
  EX (shift_orig_2: Z)  (d1_orig_2: Z)  (d0_orig_2: Z)  (di_orig_2: Z)  (tp: Z) ,
  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (1 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (0 < d_orig) ”
  &&  “ (d1_orig_2 = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig_2) ”
  &&  “ (d1_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig_2) ”
  &&  “ (di_orig_2 <= UINT_MAX) ”
  &&  “ (((di_orig_2 + UINT_MOD ) * (UINT_MOD * d1_orig_2 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig_2 + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig_2 ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 = 0) ”
  &&  “ (tp <> np0) ”
  &&  “ (nn0 = nn0) ”
  &&  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (UIntArray.undef_full tp nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig_2)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (retval: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (shift_orig > 0)) (PreH3 : (nn0 > 0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (list_within_bound UINT_MOD l_np )) (PreH20 : (qp0 = 0)),
  TT && emp 
|--
  EX (d0_orig_2: Z) ,
  “ (1 <= shift_orig) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) )) ”
  &&  “ (retval <> np0) ”
  &&  emp
).

Definition mpn_div_qr_1_preinv_entail_wit_2_2 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (shift_orig > 0)) (PreH3 : (nn0 > 0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (list_within_bound UINT_MOD l_np )) (PreH20 : (qp0 <> 0)) (PreH21 : (qp0 <> np0)),
  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d1_orig_2: Z)  (d0_orig_2: Z)  (di_orig_2: Z) ,
  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (1 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (0 < d_orig) ”
  &&  “ (d1_orig_2 = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig_2) ”
  &&  “ (d1_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig_2) ”
  &&  “ (di_orig_2 <= UINT_MAX) ”
  &&  “ (((di_orig_2 + UINT_MOD ) * (UINT_MOD * d1_orig_2 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig_2 + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig_2 ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (qp0 <> np0) ”
  &&  “ (0 = 0) ”
  &&  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig_2)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (shift_orig > 0)) (PreH3 : (nn0 > 0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (list_within_bound UINT_MOD l_np )) (PreH20 : (qp0 <> 0)) (PreH21 : (qp0 <> np0)),
  TT && emp 
|--
  EX (d0_orig_2: Z) ,
  “ (1 <= shift_orig) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * (d_orig * (Z.pow (2) (shift_orig)) ) ) )) ”
  &&  emp
).

Definition mpn_div_qr_1_preinv_entail_wit_3_1 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tp: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 = 0)) (PreH22 : (tp <> np0)) (PreH23 : (tn = nn0)),
  (UIntArray.full tp nn0 l_out )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur: (@list Z))  (l_done: (@list Z))  (qv_done: Z)  (carry: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn0 - 1 )) ”
  &&  “ ((nn0 - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - ((nn0 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) * d1_orig ) + (retval * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (tp = tp) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full tp nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tp: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 = 0)) (PreH22 : (tp <> np0)) (PreH23 : (tn = nn0)),
  TT && emp 
|--
  EX (d0_orig_2: Z)  (l_done: (@list Z))  (carry: Z) ,
  “ (0 <= shift_orig) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ ((-1) <= (((@Zlength Z) (l_out)) - 1 )) ”
  &&  “ ((((@Zlength Z) (l_out)) - 1 ) < ((@Zlength Z) (l_out))) ”
  &&  “ (((@Zlength Z) (l_done)) = (((@Zlength Z) (l_out)) - ((((@Zlength Z) (l_out)) - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (((@Zlength Z) (l_out)))) ) + (list_to_Z (UINT_MOD) (l_out)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((((@Zlength Z) (l_out)) - 1 ) + 1 ))) ) * (d_orig * (Z.pow (2) (shift_orig)) ) ) + (retval * (Z.pow (UINT_MOD) (((((@Zlength Z) (l_out)) - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((((@Zlength Z) (l_out)) - 1 ) + 1 )) (l_out)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (((@Zlength Z) (l_out)))) ) + (list_to_Z (UINT_MOD) (l_out)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  emp
).

Definition mpn_div_qr_1_preinv_entail_wit_3_2 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 <> 0)) (PreH22 : (qp0 <> np0)) (PreH23 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_out )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur: (@list Z))  (l_done: (@list Z))  (qv_done: Z)  (carry: Z)  (tn_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn0 - 1 )) ”
  &&  “ ((nn0 - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - ((nn0 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) * d1_orig ) + (retval * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (qp0 = qp0) ”
  &&  “ (qp0 = qp0) ”
  &&  “ (tn_2 = 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  ((( &( "tn" ) )) # Int  |-> tn_2)
  **  (UIntArray.seg qp0 0 ((nn0 - 1 ) + 1 ) ((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 ((nn0 - 1 ) + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tn: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = nn0)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (((list_to_Z (UINT_MOD) (l_out)) + (retval * (Z.pow (UINT_MOD) (nn0)) ) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH4 : (nn0 > 0)) (PreH5 : (nn0 <= INT_MAX)) (PreH6 : (1 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (0 < d_orig)) (PreH9 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH10 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH12 : (d1_orig <= UINT_MAX)) (PreH13 : (0 <= d0_orig)) (PreH14 : (d0_orig <= UINT_MAX)) (PreH15 : (0 <= di_orig)) (PreH16 : (di_orig <= UINT_MAX)) (PreH17 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH18 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (qp0 <> 0)) (PreH22 : (qp0 <> np0)) (PreH23 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_out )
|--
  EX (d0_orig_2: Z)  (l_cur: (@list Z))  (l_done: (@list Z))  (carry: Z) ,
  “ (tn = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn0 - 1 )) ”
  &&  “ ((nn0 - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - ((nn0 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) * d1_orig ) + (retval * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  (UIntArray.seg qp0 0 ((nn0 - 1 ) + 1 ) ((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 ((nn0 - 1 ) + 1 ) nn0 l_done )
).

Definition mpn_div_qr_1_preinv_entail_wit_3_3 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 <> 0)) (PreH20 : (qp0 <> np0)),
  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur: (@list Z))  (l_done: (@list Z))  (qv_done: Z)  (carry: Z)  (tn: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn0 - 1 )) ”
  &&  “ ((nn0 - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - ((nn0 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) * d1_orig ) + (0 * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np0 = np0) ”
  &&  “ (0 = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np0 nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 ((nn0 - 1 ) + 1 ) )
  **  (UIntArray.seg qp0 ((nn0 - 1 ) + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 <> 0)) (PreH20 : (qp0 <> np0)),
  (UIntArray.undef_full qp0 nn0 )
|--
  EX (d0_orig_2: Z)  (l_done: (@list Z)) ,
  “ (shift_orig = 0) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (0)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (0)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn0 - 1 )) ”
  &&  “ ((nn0 - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - ((nn0 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < d1_orig) ”
  &&  “ (((0 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_np)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) * d1_orig ) + (0 * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_np)))) )) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.undef_seg qp0 0 ((nn0 - 1 ) + 1 ) )
  **  (UIntArray.seg qp0 ((nn0 - 1 ) + 1 ) nn0 l_done )
).

Definition mpn_div_qr_1_preinv_entail_wit_3_4 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (shift_orig <= 0)) (PreH2 : (nn0 > 0)) (PreH3 : (nn0 <= INT_MAX)) (PreH4 : (0 < d_orig)) (PreH5 : (0 <= shift_orig)) (PreH6 : (shift_orig < 32)) (PreH7 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH8 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH10 : (d1_orig <= UINT_MAX)) (PreH11 : (0 <= d0_orig)) (PreH12 : (d0_orig <= UINT_MAX)) (PreH13 : (0 <= di_orig)) (PreH14 : (di_orig <= UINT_MAX)) (PreH15 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (list_within_bound UINT_MOD l_np )) (PreH19 : (qp0 = 0)),
  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
  **  ((( &( "tn" ) )) # Int  |-> 0)
|--
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur: (@list Z))  (l_done: (@list Z))  (qv_done: Z)  (carry: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn0 - 1 )) ”
  &&  “ ((nn0 - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - ((nn0 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) * d1_orig ) + (0 * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np0 = 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
  ||
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur: (@list Z))  (l_done: (@list Z))  (qv_done: Z)  (carry: Z)  (tn: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn0 - 1 )) ”
  &&  “ ((nn0 - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - ((nn0 - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) * d1_orig ) + (0 * (Z.pow (UINT_MOD) (((nn0 - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn0 - 1 ) + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np0 = np0) ”
  &&  “ (0 = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 = 0) ”
  &&  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np0 nn0 l_cur )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
.

Definition mpn_div_qr_1_preinv_entail_wit_4_1 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 <> 0)) (PreH39 : (np = qp0)) (PreH40 : (tp = qp0)) (PreH41 : (tn = 0)) (PreH42 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (qv_done_2: Z)  (carry_2: Z)  (r_old: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (0 <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = qv_done_2) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= r_old) ”
  &&  “ (r_old < d1_orig) ”
  &&  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (np = qp0) ”
  &&  “ (tp = qp0) ”
  &&  “ (tn = 0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur_2)) 0) ) = ((qv * d1_orig ) + rv )) ”
  &&  (UIntArray.seg qp0 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur_2)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done_2 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 <> 0)) (PreH39 : (np = qp0)) (PreH40 : (tp = qp0)) (PreH41 : (tn = 0)) (PreH42 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  TT && emp 
|--
  EX (d0_orig_2: Z)  (carry_2: Z)  (r_old: Z) ,
  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= nn) ”
  &&  “ (((@Zlength Z) (l_cur)) = ((@Zlength Z) (l_np))) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= r_old) ”
  &&  “ (r_old < (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (((@Zlength Z) (l_np)))) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * (d_orig * (Z.pow (2) (shift_orig)) ) ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (((@Zlength Z) (l_np)))) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * (d_orig * (Z.pow (2) (shift_orig)) ) ) + rv )) ”
  &&  emp
).

Definition mpn_div_qr_1_preinv_entail_wit_4_2 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig = 0)) (PreH38 : (carry = 0)) (PreH39 : (l_cur = l_np)) (PreH40 : (np = np0)) (PreH41 : (tp = 0)) (PreH42 : (tn = 0)) (PreH43 : (qp0 <> 0)),
  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (qv_done_2: Z)  (carry_2: Z)  (r_old: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (0 <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = qv_done_2) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= r_old) ”
  &&  “ (r_old < d1_orig) ”
  &&  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry_2 = 0) ”
  &&  “ (l_cur_2 = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (((r_old * UINT_MOD ) + (Znth nn l_cur_2 0) ) = ((qv * d1_orig ) + rv )) ”
  &&  (UIntArray.full np nn0 l_cur_2 )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done_2 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 <> 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig = 0)) (PreH38 : (carry = 0)) (PreH39 : (l_cur = l_np)) (PreH40 : (np = np0)) (PreH41 : (tp = 0)) (PreH42 : (tn = 0)) (PreH43 : (qp0 <> 0)),
  TT && emp 
|--
  EX (d0_orig_2: Z)  (r_old: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 < 32) ”
  &&  “ ((d_orig * (Z.pow (2) (0)) ) = (d_orig * (Z.pow (2) (0)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (0)) ) < UINT_MOD) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= nn) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ (0 <= r_old) ”
  &&  “ (r_old < (d_orig * (Z.pow (2) (0)) )) ”
  &&  “ (((0 * (Z.pow (UINT_MOD) (((@Zlength Z) (l_np)))) ) + (list_to_Z (UINT_MOD) (l_np)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * (d_orig * (Z.pow (2) (0)) ) ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_np)))) )) ”
  &&  “ (((r_old * UINT_MOD ) + (Znth nn l_np 0) ) = ((qv * (d_orig * (Z.pow (2) (0)) ) ) + rv )) ”
  &&  emp
).

Definition mpn_div_qr_1_preinv_entail_wit_5_1 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig > 0)) (PreH36 : (np = qp0)) (PreH37 : (tp = qp0)) (PreH38 : (tn = 0)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH40 : (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.full qp0 (nn + 1 ) ((@replace_Znth Z) (nn) (qv) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (qv_done_2: Z)  (carry_2: Z)  (tn_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = qv_done_2) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * d1_orig ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (np = qp0) ”
  &&  “ (tp = qp0) ”
  &&  “ (tn_2 = 0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  ((( &( "tn" ) )) # Int  |-> tn_2)
  **  (UIntArray.seg np 0 ((nn - 1 ) + 1 ) ((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)) )
  **  (UIntArray.seg qp0 ((nn - 1 ) + 1 ) nn0 l_done_2 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig > 0)) (PreH36 : (np = qp0)) (PreH37 : (tp = qp0)) (PreH38 : (tn = 0)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH40 : (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.full qp0 (nn + 1 ) ((@replace_Znth Z) (nn) (qv) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
|--
  EX (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (carry_2: Z) ,
  “ (tn = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * d1_orig ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (np = qp0) ”
  &&  “ (tp = qp0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  (UIntArray.seg np 0 ((nn - 1 ) + 1 ) ((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)) )
  **  (UIntArray.seg qp0 ((nn - 1 ) + 1 ) nn0 l_done_2 )
).

Definition mpn_div_qr_1_preinv_entail_wit_5_2 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig = 0)) (PreH36 : (carry = 0)) (PreH37 : (l_cur = l_np)) (PreH38 : (np = np0)) (PreH39 : (tp = 0)) (PreH40 : (tn = 0)) (PreH41 : (((r_old * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.undef_seg qp0 0 nn )
  **  (((qp0 + (nn * sizeof(UINT)))) # UInt  |-> qv)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (qv_done_2: Z)  (carry_2: Z)  (tn_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = qv_done_2) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * d1_orig ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry_2 = 0) ”
  &&  “ (l_cur_2 = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn_2 = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  ((( &( "tn" ) )) # Int  |-> tn_2)
  **  (UIntArray.full np nn0 l_cur_2 )
  **  (UIntArray.undef_seg qp0 0 ((nn - 1 ) + 1 ) )
  **  (UIntArray.seg qp0 ((nn - 1 ) + 1 ) nn0 l_done_2 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (qv >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : (0 <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r_old)) (PreH29 : (r_old < d1_orig)) (PreH30 : (0 <= qv)) (PreH31 : (qv <= UINT_MAX)) (PreH32 : (0 <= rv)) (PreH33 : (rv < d1_orig)) (PreH34 : (qp0 <> 0)) (PreH35 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH36 : (shift_orig = 0)) (PreH37 : (carry = 0)) (PreH38 : (l_cur = l_np)) (PreH39 : (np = np0)) (PreH40 : (tp = 0)) (PreH41 : (tn = 0)) (PreH42 : (((r_old * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))),
  (((qp0 + (nn * sizeof(UINT)))) # UInt  |-> qv)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
|--
  EX (d0_orig_2: Z)  (l_done_2: (@list Z)) ,
  “ (l_cur = l_np) ”
  &&  “ (tn = 0) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (0)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (0)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (((0 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_np)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * d1_orig ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_np)))) )) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.seg qp0 ((nn - 1 ) + 1 ) nn0 l_done_2 )
).

Definition mpn_div_qr_1_preinv_entail_wit_5_3 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 = 0)) (PreH39 : (np = tp)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (qv_done_2: Z)  (carry_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = qv_done_2) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * d1_orig ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  (UIntArray.full np nn0 l_cur_2 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig > 0)) (PreH38 : (qp0 = 0)) (PreH39 : (np = tp)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  TT && emp 
|--
  EX (d0_orig_2: Z)  (l_done_2: (@list Z))  (carry_2: Z) ,
  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < ((@Zlength Z) (l_np))) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (((@Zlength Z) (l_np)) - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (((@Zlength Z) (l_np)))) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * (d_orig * (Z.pow (2) (shift_orig)) ) ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur)))) )) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (((@Zlength Z) (l_np)))) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  emp
).

Definition mpn_div_qr_1_preinv_entail_wit_5_4 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z) (qv: Z) (rv: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (0 <= qv)) (PreH3 : (qv <= UINT_MAX)) (PreH4 : (0 <= rv)) (PreH5 : (rv < d1_orig)) (PreH6 : (((r * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))) (PreH7 : (nn >= 0)) (PreH8 : (0 < d_orig)) (PreH9 : (0 <= shift_orig)) (PreH10 : (shift_orig < 32)) (PreH11 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH12 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH13 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH14 : (d1_orig <= UINT_MAX)) (PreH15 : (0 <= d0_orig)) (PreH16 : (d0_orig <= UINT_MAX)) (PreH17 : (0 <= di_orig)) (PreH18 : (di_orig <= UINT_MAX)) (PreH19 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH21 : ((-1) <= nn)) (PreH22 : (nn < nn0)) (PreH23 : (nn0 > 0)) (PreH24 : (nn0 <= INT_MAX)) (PreH25 : (((@Zlength Z) (l_np)) = nn0)) (PreH26 : (((@Zlength Z) (l_cur)) = nn0)) (PreH27 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH28 : (list_within_bound UINT_MOD l_np )) (PreH29 : (list_within_bound UINT_MOD l_cur )) (PreH30 : (list_within_bound UINT_MOD l_done )) (PreH31 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH32 : (0 <= carry)) (PreH33 : (carry <= UINT_MAX)) (PreH34 : (0 <= r)) (PreH35 : (r < d1_orig)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH37 : (shift_orig = 0)) (PreH38 : (carry = 0)) (PreH39 : (l_cur = l_np)) (PreH40 : (np = np0)) (PreH41 : (tp = 0)) (PreH42 : (tn = 0)) (PreH43 : (qp0 = 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (qv_done_2: Z)  (carry_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = qv_done_2) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * d1_orig ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np nn0 l_cur_2 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
  ||
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_done_2: (@list Z))  (qv_done_2: Z)  (carry_2: Z)  (tn_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= (nn - 1 )) ”
  &&  “ ((nn - 1 ) < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done_2)) = (nn0 - ((nn - 1 ) + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_done_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done_2)) = qv_done_2) ”
  &&  “ (0 <= carry_2) ”
  &&  “ (carry_2 <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((((list_to_Z (UINT_MOD) (l_done_2)) * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) * d1_orig ) + (rv * (Z.pow (UINT_MOD) (((nn - 1 ) + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) (((nn - 1 ) + 1 )) (l_cur_2)))) )) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry_2 = 0) ”
  &&  “ (l_cur_2 = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn_2 = 0) ”
  &&  “ (qp0 = 0) ”
  &&  ((( &( "tn" ) )) # Int  |-> tn_2)
  **  (UIntArray.full np nn0 l_cur_2 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
.

Definition mpn_div_qr_1_preinv_entail_wit_6_1 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (nn < 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 = 0)) (PreH33 : (np = tp)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (qv: Z)  (carry_2: Z)  (tmp_val: Z)  (tmp_len: Z)  (np_2: Z)  (tp_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np_2 = tp_2) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> np_2)
  **  ((( &( "tp" ) )) # Ptr  |-> tp_2)
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp_2 tmp_val tmp_len )
  **  (UIntArray.undef_seg tp_2 tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
) \/
(
forall (qp0: Z) (nn0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (nn < 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 = 0)) (PreH33 : (np = tp)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
|--
  EX (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (carry_2: Z)  (tmp_val: Z)  (tmp_len: Z) ,
  “ (tp = np) ”
  &&  “ (tp = np) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = (((list_to_Z (UINT_MOD) (l_q)) * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  (mpd_store_Z_compact UINT_MOD np tmp_val tmp_len )
  **  (UIntArray.undef_seg np tmp_len nn0 )
).

Definition mpn_div_qr_1_preinv_entail_wit_6_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn < 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (np = qp0)) (PreH34 : (tp = qp0)) (PreH35 : (tn = 0)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (qv: Z)  (carry_2: Z)  (tn_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (tn_2 = 0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  ((( &( "np" ) )) # Ptr  |-> qp0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> tn_2)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
  ||
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (qv: Z)  (carry_2: Z)  (np_2: Z)  (tp_2: Z)  (tn_3: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry_2 = 0) ”
  &&  “ (l_cur_2 = l_np) ”
  &&  “ (np_2 = np0) ”
  &&  “ (tp_2 = 0) ”
  &&  “ (tn_3 = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> np_2)
  **  ((( &( "tp" ) )) # Ptr  |-> tp_2)
  **  ((( &( "tn" ) )) # Int  |-> tn_3)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
.

Definition mpn_div_qr_1_preinv_entail_wit_6_3 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn < 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)),
  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (qv: Z)  (carry_2: Z)  (tn_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (tn_2 = 0) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  ((( &( "np" ) )) # Ptr  |-> qp0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  ((( &( "tn" ) )) # Int  |-> tn_2)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
  ||
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (qv: Z)  (carry_2: Z)  (np_2: Z)  (tp_2: Z)  (tn_3: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry_2 = 0) ”
  &&  “ (l_cur_2 = l_np) ”
  &&  “ (np_2 = np0) ”
  &&  “ (tp_2 = 0) ”
  &&  “ (tn_3 = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> np_2)
  **  ((( &( "tp" ) )) # Ptr  |-> tp_2)
  **  ((( &( "tn" ) )) # Int  |-> tn_3)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
.

Definition mpn_div_qr_1_preinv_entail_wit_6_4 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn < 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 = 0)),
  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np nn0 l_cur )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (qv: Z)  (carry_2: Z)  (tmp_val: Z)  (tmp_len: Z)  (np_2: Z)  (tp_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig_2 > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np_2 = tp_2) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> np_2)
  **  ((( &( "tp" ) )) # Ptr  |-> tp_2)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp_2 tmp_val tmp_len )
  **  (UIntArray.undef_seg tp_2 tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
  ||
  (EX (shift_orig_2: Z)  (d0_orig_2: Z)  (l_cur_2: (@list Z))  (l_q: (@list Z))  (qv: Z)  (carry_2: Z)  (np_3: Z)  (tp_3: Z)  (tn_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig_2) ”
  &&  “ (shift_orig_2 < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig_2)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig_2)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig_2) ”
  &&  “ (d0_orig_2 <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur_2)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur_2 ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry_2 * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur_2)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig_2 = 0) ”
  &&  “ (carry_2 = 0) ”
  &&  “ (l_cur_2 = l_np) ”
  &&  “ (np_3 = np0) ”
  &&  “ (tp_3 = 0) ”
  &&  “ (tn_2 = 0) ”
  &&  “ (qp0 = 0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> np_3)
  **  ((( &( "tp" ) )) # Ptr  |-> tp_3)
  **  ((( &( "tn" ) )) # Int  |-> tn_2)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig_2)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
.

Definition mpn_div_qr_1_preinv_entail_wit_7_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (tmp_val: Z) (tmp_len: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 = 0)) (PreH29 : (np = tp)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (0 <= tmp_len)) (PreH32 : (tmp_len <= nn0)) (PreH33 : (nn0 = 0)),
  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  (“ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (nn0 = 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (nn0 = 0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> qp0)
  **  ((( &( "tp" ) )) # Ptr  |-> qp0)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
  ||
  (EX (np_2: Z)  (tp_2: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np_2 = np0) ”
  &&  “ (tp_2 = 0) ”
  &&  “ (nn0 = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (nn0 = 0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> np_2)
  **  ((( &( "tp" ) )) # Ptr  |-> tp_2)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
  ||
  (EX (np_3: Z)  (tp_3: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np_3 = np0) ”
  &&  “ (tp_3 = 0) ”
  &&  “ (nn0 = 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (nn0 = 0) ”
  &&  ((( &( "np" ) )) # Ptr  |-> np_3)
  **  ((( &( "tp" ) )) # Ptr  |-> tp_3)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig))
.

Definition mpn_div_qr_1_preinv_entail_wit_7_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 <> 0)) (PreH29 : (tn = 0)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (tn = 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (tn = 0) ”
  &&  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_entail_wit_7_3 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 <> 0)) (PreH34 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (tn = 0) ”
  &&  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_entail_wit_7_4 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 = 0)) (PreH34 : (tn = 0)),
  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (tn = 0) ”
  &&  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_entail_wit_8_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (tmp_val: Z) (tmp_len: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 = 0)) (PreH29 : (np = tp)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (0 <= tmp_len)) (PreH32 : (tmp_len <= nn0)) (PreH33 : (nn0 <> 0)),
  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  “ (nn0 <> 0) ”
  &&  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_entail_wit_8_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 <> 0)) (PreH29 : (tn = 0)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (tn <> 0)),
  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (tmp_val: Z)  (tmp_len: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (qp0 = qp0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  “ (nn0 <> 0) ”
  &&  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD qp0 tmp_val tmp_len )
  **  (UIntArray.undef_seg qp0 tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_entail_wit_8_3 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 <> 0)) (PreH34 : (tn <> 0)),
  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (tmp_val: Z)  (tmp_len: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  “ (nn0 <> 0) ”
  &&  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_entail_wit_8_4 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 = 0)) (PreH34 : (tn <> 0)),
  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (tmp_val: Z)  (tmp_len: Z) ,
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  “ (nn0 <> 0) ”
  &&  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_return_wit_1 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 = 0)) (PreH34 : (tn = 0)),
  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (l_q_2: (@list Z))  (qv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + (Z.shiftr r shift_orig) )) ”
  &&  “ (0 <= (Z.shiftr r shift_orig)) ”
  &&  “ ((Z.shiftr r shift_orig) < d_orig) ”
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig )
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 = 0)) (PreH38 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (l_q_2: (@list Z)) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = (((list_to_Z (UINT_MOD) (l_q_2)) * d_orig ) + (Z.shiftr r shift_orig) )) ”
  &&  “ (0 <= (Z.shiftr r shift_orig)) ”
  &&  “ ((Z.shiftr r shift_orig) < d_orig) ”
  &&  “ (qp0 = 0) ”
  &&  (store_div_inverse inv0 1 d_orig )
).

Definition mpn_div_qr_1_preinv_return_wit_2 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig = 0)) (PreH28 : (carry = 0)) (PreH29 : (l_cur = l_np)) (PreH30 : (np = np0)) (PreH31 : (tp = 0)) (PreH32 : (tn = 0)) (PreH33 : (qp0 <> 0)) (PreH34 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (l_q_2: (@list Z))  (qv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + (Z.shiftr r shift_orig) )) ”
  &&  “ (0 <= (Z.shiftr r shift_orig)) ”
  &&  “ ((Z.shiftr r shift_orig) < d_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 nn0 l_q_2 )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig )
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)) (PreH38 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Z.shiftr r 0) < d_orig) ”
  &&  “ (0 <= (Z.shiftr r 0)) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + (Z.shiftr r 0) )) ”
  &&  (store_div_inverse inv0 1 d_orig )
).

Definition mpn_div_qr_1_preinv_return_wit_2_split_goal_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)) (PreH38 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Z.shiftr r 0) < d_orig) ”
.

Definition mpn_div_qr_1_preinv_return_wit_2_split_goal_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)) (PreH38 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Z.shiftr r 0)) ”
.

Definition mpn_div_qr_1_preinv_return_wit_2_split_goal_3 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)) (PreH38 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + (Z.shiftr r 0) )) ”
.

Definition mpn_div_qr_1_preinv_return_wit_2_split_goal_spatial :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)) (PreH38 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  (store_div_inverse inv0 1 d_orig )
.

Definition mpn_div_qr_1_preinv_return_wit_3 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 <> 0)) (PreH29 : (tn = 0)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (tn = 0)),
  (UIntArray.full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (l_q_2: (@list Z))  (qv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + (Z.shiftr r shift_orig) )) ”
  &&  “ (0 <= (Z.shiftr r shift_orig)) ”
  &&  “ ((Z.shiftr r shift_orig) < d_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  (UIntArray.full qp0 nn0 l_q_2 )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig )
) \/
(
forall (qp0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (tn = 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH35 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Z.shiftr r shift_orig) < d_orig) ”
  &&  “ (0 <= (Z.shiftr r shift_orig)) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + (Z.shiftr r shift_orig) )) ”
  &&  (store_div_inverse inv0 1 d_orig )
).

Definition mpn_div_qr_1_preinv_return_wit_3_split_goal_1 :=
forall (qp0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (tn = 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH35 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Z.shiftr r shift_orig) < d_orig) ”
.

Definition mpn_div_qr_1_preinv_return_wit_3_split_goal_2 :=
forall (qp0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (tn = 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH35 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Z.shiftr r shift_orig)) ”
.

Definition mpn_div_qr_1_preinv_return_wit_3_split_goal_3 :=
forall (qp0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (tn = 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH35 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + (Z.shiftr r shift_orig) )) ”
.

Definition mpn_div_qr_1_preinv_return_wit_3_split_goal_spatial :=
forall (qp0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (nn: Z) (r: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (tn = 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH35 : (tn = 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  (store_div_inverse inv0 1 d_orig )
.

Definition mpn_div_qr_1_preinv_return_wit_4 :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (tmp_len: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 = 0)) (PreH29 : (np = tp)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (0 <= tmp_len)) (PreH32 : (tmp_len <= nn0)) (PreH33 : (nn0 <> 0)),
  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (l_q_2: (@list Z))  (qv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv_2 * d_orig ) + (Z.shiftr r shift_orig) )) ”
  &&  “ (0 <= (Z.shiftr r shift_orig)) ”
  &&  “ ((Z.shiftr r shift_orig) < d_orig) ”
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig )
) \/
(
forall (qp0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (tmp_len: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (di_orig >= 0)) (PreH3 : (d1_orig >= 0)) (PreH4 : (shift_orig >= 0)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (nn = (-1))) (PreH19 : (nn0 > 0)) (PreH20 : (nn0 <= INT_MAX)) (PreH21 : (((@Zlength Z) (l_np)) = nn0)) (PreH22 : (((@Zlength Z) (l_cur)) = nn0)) (PreH23 : (((@Zlength Z) (l_q)) = nn0)) (PreH24 : (list_within_bound UINT_MOD l_np )) (PreH25 : (list_within_bound UINT_MOD l_cur )) (PreH26 : (list_within_bound UINT_MOD l_q )) (PreH27 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH28 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH29 : (0 <= r)) (PreH30 : (r < d1_orig)) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 = 0)) (PreH33 : (np = tp)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH35 : (0 <= tmp_len)) (PreH36 : (tmp_len <= nn0)) (PreH37 : (nn0 <> 0)),
  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  EX (l_q_2: (@list Z)) ,
  “ (((@Zlength Z) (l_q_2)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = (((list_to_Z (UINT_MOD) (l_q_2)) * d_orig ) + (Z.shiftr r shift_orig) )) ”
  &&  “ (0 <= (Z.shiftr r shift_orig)) ”
  &&  “ ((Z.shiftr r shift_orig) < d_orig) ”
  &&  “ (qp0 = 0) ”
  &&  (store_div_inverse inv0 1 d_orig )
).

Definition mpn_div_qr_1_preinv_partial_solve_wit_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z)  (PreH1 : (qp0 = 0)) (PreH2 : (shift_orig > 0)) (PreH3 : (nn0 > 0)) (PreH4 : (nn0 <= INT_MAX)) (PreH5 : (0 < d_orig)) (PreH6 : (0 <= shift_orig)) (PreH7 : (shift_orig < 32)) (PreH8 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH9 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH11 : (d1_orig <= UINT_MAX)) (PreH12 : (0 <= d0_orig)) (PreH13 : (d0_orig <= UINT_MAX)) (PreH14 : (0 <= di_orig)) (PreH15 : (di_orig <= UINT_MAX)) (PreH16 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH17 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (list_within_bound UINT_MOD l_np )) (PreH20 : (qp0 = 0)),
  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (nn0 >= 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 = 0) ”
  &&  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tp: Z) (tn: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (1 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (0 < d_orig)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 = 0)) (PreH19 : (tp <> np0)) (PreH20 : (tn = nn0)),
  (UIntArray.undef_full tp nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (tp <> np0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (1 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (1 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (0 < d_orig) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 = 0) ”
  &&  “ (tp <> np0) ”
  &&  “ (tn = nn0) ”
  &&  (UIntArray.undef_full tp nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_3 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (tn: Z)  (PreH1 : (nn0 > 0)) (PreH2 : (nn0 <= INT_MAX)) (PreH3 : (1 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (0 < d_orig)) (PreH6 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH7 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH9 : (d1_orig <= UINT_MAX)) (PreH10 : (0 <= d0_orig)) (PreH11 : (d0_orig <= UINT_MAX)) (PreH12 : (0 <= di_orig)) (PreH13 : (di_orig <= UINT_MAX)) (PreH14 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH16 : (((@Zlength Z) (l_np)) = nn0)) (PreH17 : (list_within_bound UINT_MOD l_np )) (PreH18 : (qp0 <> 0)) (PreH19 : (qp0 <> np0)) (PreH20 : (tn = 0)),
  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (qp0 <> np0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (1 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (1 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (0 < d_orig) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (qp0 <> np0) ”
  &&  “ (tn = 0) ”
  &&  (UIntArray.undef_full qp0 nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_4 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 = 0)) (PreH33 : (np = tp)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  (((np + (nn * sizeof(UINT)))) # UInt  |-> (Znth nn l_cur 0))
  **  (UIntArray.missing_i np nn 0 nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_5 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (np = qp0)) (PreH34 : (tp = qp0)) (PreH35 : (tn = 0)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (np = qp0) ”
  &&  “ (tp = qp0) ”
  &&  “ (tn = 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  (((np + (nn * sizeof(UINT)))) # UInt  |-> (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0))
  **  (UIntArray.missing_i np nn 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_6 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)),
  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  (((np + (nn * sizeof(UINT)))) # UInt  |-> (Znth nn l_cur 0))
  **  (UIntArray.missing_i np nn 0 nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_7 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 = 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 = 0) ”
  &&  (((np + (nn * sizeof(UINT)))) # UInt  |-> (Znth nn l_cur 0))
  **  (UIntArray.missing_i np nn 0 nn0 l_cur )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_8_pure :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 = 0)) (PreH33 : (np = tp)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth nn l_cur 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth nn l_cur 0)) ”
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (nn <= INT_MAX)) (PreH8 : (nn0 >= INT_MIN)) (PreH9 : (nn >= INT_MIN)) (PreH10 : (nn >= 0)) (PreH11 : (0 < d_orig)) (PreH12 : (0 <= shift_orig)) (PreH13 : (shift_orig < 32)) (PreH14 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH15 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH16 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH17 : (d1_orig <= UINT_MAX)) (PreH18 : (0 <= d0_orig)) (PreH19 : (d0_orig <= UINT_MAX)) (PreH20 : (0 <= di_orig)) (PreH21 : (di_orig <= UINT_MAX)) (PreH22 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH23 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH24 : ((-1) <= nn)) (PreH25 : (nn < nn0)) (PreH26 : (nn0 > 0)) (PreH27 : (nn0 <= INT_MAX)) (PreH28 : (((@Zlength Z) (l_np)) = nn0)) (PreH29 : (((@Zlength Z) (l_cur)) = nn0)) (PreH30 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH31 : (list_within_bound UINT_MOD l_np )) (PreH32 : (list_within_bound UINT_MOD l_cur )) (PreH33 : (list_within_bound UINT_MOD l_done )) (PreH34 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH35 : (0 <= carry)) (PreH36 : (carry <= UINT_MAX)) (PreH37 : (0 <= r)) (PreH38 : (r < d1_orig)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH40 : (shift_orig > 0)) (PreH41 : (qp0 = 0)) (PreH42 : (np = tp)) (PreH43 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth nn l_cur 0)) ”
  &&  “ ((Znth nn l_cur 0) <= UINT_MAX) ”
).

Definition mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (nn <= INT_MAX)) (PreH8 : (nn0 >= INT_MIN)) (PreH9 : (nn >= INT_MIN)) (PreH10 : (nn >= 0)) (PreH11 : (0 < d_orig)) (PreH12 : (0 <= shift_orig)) (PreH13 : (shift_orig < 32)) (PreH14 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH15 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH16 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH17 : (d1_orig <= UINT_MAX)) (PreH18 : (0 <= d0_orig)) (PreH19 : (d0_orig <= UINT_MAX)) (PreH20 : (0 <= di_orig)) (PreH21 : (di_orig <= UINT_MAX)) (PreH22 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH23 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH24 : ((-1) <= nn)) (PreH25 : (nn < nn0)) (PreH26 : (nn0 > 0)) (PreH27 : (nn0 <= INT_MAX)) (PreH28 : (((@Zlength Z) (l_np)) = nn0)) (PreH29 : (((@Zlength Z) (l_cur)) = nn0)) (PreH30 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH31 : (list_within_bound UINT_MOD l_np )) (PreH32 : (list_within_bound UINT_MOD l_cur )) (PreH33 : (list_within_bound UINT_MOD l_done )) (PreH34 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH35 : (0 <= carry)) (PreH36 : (carry <= UINT_MAX)) (PreH37 : (0 <= r)) (PreH38 : (r < d1_orig)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH40 : (shift_orig > 0)) (PreH41 : (qp0 = 0)) (PreH42 : (np = tp)) (PreH43 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth nn l_cur 0)) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (nn <= INT_MAX)) (PreH8 : (nn0 >= INT_MIN)) (PreH9 : (nn >= INT_MIN)) (PreH10 : (nn >= 0)) (PreH11 : (0 < d_orig)) (PreH12 : (0 <= shift_orig)) (PreH13 : (shift_orig < 32)) (PreH14 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH15 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH16 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH17 : (d1_orig <= UINT_MAX)) (PreH18 : (0 <= d0_orig)) (PreH19 : (d0_orig <= UINT_MAX)) (PreH20 : (0 <= di_orig)) (PreH21 : (di_orig <= UINT_MAX)) (PreH22 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH23 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH24 : ((-1) <= nn)) (PreH25 : (nn < nn0)) (PreH26 : (nn0 > 0)) (PreH27 : (nn0 <= INT_MAX)) (PreH28 : (((@Zlength Z) (l_np)) = nn0)) (PreH29 : (((@Zlength Z) (l_cur)) = nn0)) (PreH30 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH31 : (list_within_bound UINT_MOD l_np )) (PreH32 : (list_within_bound UINT_MOD l_cur )) (PreH33 : (list_within_bound UINT_MOD l_done )) (PreH34 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH35 : (0 <= carry)) (PreH36 : (carry <= UINT_MAX)) (PreH37 : (0 <= r)) (PreH38 : (r < d1_orig)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH40 : (shift_orig > 0)) (PreH41 : (qp0 = 0)) (PreH42 : (np = tp)) (PreH43 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> nn0)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth nn l_cur 0) <= UINT_MAX) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_8_aux :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 = 0)) (PreH33 : (np = tp)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (0 <= (Znth nn l_cur 0)) ”
  &&  “ ((Znth nn l_cur 0) <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  ((( &( "r" ) )) # UInt  |->_)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_8 := mpn_div_qr_1_preinv_partial_solve_wit_8_pure -> mpn_div_qr_1_preinv_partial_solve_wit_8_aux.

Definition mpn_div_qr_1_preinv_partial_solve_wit_9_pure :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (np = qp0)) (PreH34 : (tp = qp0)) (PreH35 : (tn = 0)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0)) ”
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig > 0)) (PreH42 : (qp0 <> 0)) (PreH43 : (np = qp0)) (PreH44 : (tp = qp0)) (PreH45 : (tn = 0)) (PreH46 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0)) ”
  &&  “ ((Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) <= UINT_MAX) ”
).

Definition mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig > 0)) (PreH42 : (qp0 <> 0)) (PreH43 : (np = qp0)) (PreH44 : (tp = qp0)) (PreH45 : (tn = 0)) (PreH46 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0)) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig > 0)) (PreH42 : (qp0 <> 0)) (PreH43 : (np = qp0)) (PreH44 : (tp = qp0)) (PreH45 : (tn = 0)) (PreH46 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) <= UINT_MAX) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_9_aux :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig > 0)) (PreH32 : (qp0 <> 0)) (PreH33 : (np = qp0)) (PreH34 : (tp = qp0)) (PreH35 : (tn = 0)) (PreH36 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))),
  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (0 <= (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0)) ”
  &&  “ ((Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (np = qp0) ”
  &&  “ (tp = qp0) ”
  &&  “ (tn = 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  ((( &( "r" ) )) # UInt  |->_)
  **  (UIntArray.seg np 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_9 := mpn_div_qr_1_preinv_partial_solve_wit_9_pure -> mpn_div_qr_1_preinv_partial_solve_wit_9_aux.

Definition mpn_div_qr_1_preinv_partial_solve_wit_10_pure :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth nn l_np 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth nn l_np 0)) ”
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig = 0)) (PreH42 : (carry = 0)) (PreH43 : (l_cur = l_np)) (PreH44 : (np = np0)) (PreH45 : (tp = 0)) (PreH46 : (tn = 0)) (PreH47 : (qp0 <> 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth nn l_np 0)) ”
  &&  “ ((Znth nn l_np 0) <= UINT_MAX) ”
).

Definition mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig = 0)) (PreH42 : (carry = 0)) (PreH43 : (l_cur = l_np)) (PreH44 : (np = np0)) (PreH45 : (tp = 0)) (PreH46 : (tn = 0)) (PreH47 : (qp0 <> 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth nn l_np 0)) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig = 0)) (PreH42 : (carry = 0)) (PreH43 : (l_cur = l_np)) (PreH44 : (np = np0)) (PreH45 : (tp = 0)) (PreH46 : (tn = 0)) (PreH47 : (qp0 <> 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth nn l_np 0) <= UINT_MAX) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_10_aux :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 <> 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (0 <= (Znth nn l_cur 0)) ”
  &&  “ ((Znth nn l_cur 0) <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 <> 0) ”
  &&  ((( &( "r" ) )) # UInt  |->_)
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_10 := mpn_div_qr_1_preinv_partial_solve_wit_10_pure -> mpn_div_qr_1_preinv_partial_solve_wit_10_aux.

Definition mpn_div_qr_1_preinv_partial_solve_wit_11_pure :=
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 = 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth nn l_np 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth nn l_np 0)) ”
) \/
(
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig = 0)) (PreH42 : (carry = 0)) (PreH43 : (l_cur = l_np)) (PreH44 : (np = np0)) (PreH45 : (tp = 0)) (PreH46 : (tn = 0)) (PreH47 : (qp0 = 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth nn l_np 0)) ”
  &&  “ ((Znth nn l_np 0) <= UINT_MAX) ”
).

Definition mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_1 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig = 0)) (PreH42 : (carry = 0)) (PreH43 : (l_cur = l_np)) (PreH44 : (np = np0)) (PreH45 : (tp = 0)) (PreH46 : (tn = 0)) (PreH47 : (qp0 = 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= (Znth nn l_np 0)) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_2 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (shift_orig <= UINT_MAX)) (PreH2 : (r <= UINT_MAX)) (PreH3 : (shift_orig >= 0)) (PreH4 : (r >= 0)) (PreH5 : (di_orig >= 0)) (PreH6 : (d1_orig >= 0)) (PreH7 : (tn <= INT_MAX)) (PreH8 : (nn <= INT_MAX)) (PreH9 : (tn >= INT_MIN)) (PreH10 : (nn >= INT_MIN)) (PreH11 : (nn >= 0)) (PreH12 : (0 < d_orig)) (PreH13 : (0 <= shift_orig)) (PreH14 : (shift_orig < 32)) (PreH15 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH16 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH17 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH18 : (d1_orig <= UINT_MAX)) (PreH19 : (0 <= d0_orig)) (PreH20 : (d0_orig <= UINT_MAX)) (PreH21 : (0 <= di_orig)) (PreH22 : (di_orig <= UINT_MAX)) (PreH23 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH24 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH25 : ((-1) <= nn)) (PreH26 : (nn < nn0)) (PreH27 : (nn0 > 0)) (PreH28 : (nn0 <= INT_MAX)) (PreH29 : (((@Zlength Z) (l_np)) = nn0)) (PreH30 : (((@Zlength Z) (l_cur)) = nn0)) (PreH31 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH32 : (list_within_bound UINT_MOD l_np )) (PreH33 : (list_within_bound UINT_MOD l_cur )) (PreH34 : (list_within_bound UINT_MOD l_done )) (PreH35 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH36 : (0 <= carry)) (PreH37 : (carry <= UINT_MAX)) (PreH38 : (0 <= r)) (PreH39 : (r < d1_orig)) (PreH40 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH41 : (shift_orig = 0)) (PreH42 : (carry = 0)) (PreH43 : (l_cur = l_np)) (PreH44 : (np = np0)) (PreH45 : (tp = 0)) (PreH46 : (tn = 0)) (PreH47 : (qp0 = 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "q" ) )) # UInt  |->_)
  **  ((( &( "d" ) )) # UInt  |-> d1_orig)
  **  ((( &( "di" ) )) # UInt  |-> di_orig)
  **  ((( &( "qp" ) )) # Ptr  |-> qp0)
  **  ((( &( "np_orig" ) )) # Ptr  |-> np0)
  **  ((( &( "inv" ) )) # Ptr  |-> inv0)
  **  ((( &( "nn" ) )) # Int  |-> nn)
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((( &( "np" ) )) # Ptr  |-> np)
  **  ((( &( "tp" ) )) # Ptr  |-> tp)
  **  ((( &( "tn" ) )) # Int  |-> tn)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ ((Znth nn l_np 0) <= UINT_MAX) ”
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_11_aux :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (nn: Z) (r: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (nn >= 0)) (PreH2 : (0 < d_orig)) (PreH3 : (0 <= shift_orig)) (PreH4 : (shift_orig < 32)) (PreH5 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH6 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH7 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH8 : (d1_orig <= UINT_MAX)) (PreH9 : (0 <= d0_orig)) (PreH10 : (d0_orig <= UINT_MAX)) (PreH11 : (0 <= di_orig)) (PreH12 : (di_orig <= UINT_MAX)) (PreH13 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH14 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH15 : ((-1) <= nn)) (PreH16 : (nn < nn0)) (PreH17 : (nn0 > 0)) (PreH18 : (nn0 <= INT_MAX)) (PreH19 : (((@Zlength Z) (l_np)) = nn0)) (PreH20 : (((@Zlength Z) (l_cur)) = nn0)) (PreH21 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH22 : (list_within_bound UINT_MOD l_np )) (PreH23 : (list_within_bound UINT_MOD l_cur )) (PreH24 : (list_within_bound UINT_MOD l_done )) (PreH25 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH26 : (0 <= carry)) (PreH27 : (carry <= UINT_MAX)) (PreH28 : (0 <= r)) (PreH29 : (r < d1_orig)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH31 : (shift_orig = 0)) (PreH32 : (carry = 0)) (PreH33 : (l_cur = l_np)) (PreH34 : (np = np0)) (PreH35 : (tp = 0)) (PreH36 : (tn = 0)) (PreH37 : (qp0 = 0)),
  (UIntArray.full np nn0 l_cur )
  **  ((( &( "r" ) )) # UInt  |-> r)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (0 <= (Znth nn l_cur 0)) ”
  &&  “ ((Znth nn l_cur 0) <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn >= 0) ”
  &&  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ ((-1) <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (qp0 = 0) ”
  &&  ((( &( "r" ) )) # UInt  |->_)
  **  (UIntArray.full np nn0 l_cur )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_11 := mpn_div_qr_1_preinv_partial_solve_wit_11_pure -> mpn_div_qr_1_preinv_partial_solve_wit_11_aux.

Definition mpn_div_qr_1_preinv_partial_solve_wit_12 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig > 0)) (PreH36 : (np = qp0)) (PreH37 : (tp = qp0)) (PreH38 : (tn = 0)) (PreH39 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH40 : (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.seg qp0 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (0 <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r_old) ”
  &&  “ (r_old < d1_orig) ”
  &&  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (np = qp0) ”
  &&  “ (tp = qp0) ”
  &&  “ (tn = 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (((r_old * UINT_MOD ) + (Znth (nn - 0 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) 0) ) = ((qv * d1_orig ) + rv )) ”
  &&  (((qp0 + (nn * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i qp0 nn 0 (nn + 1 ) ((@sublist Z) (0) ((nn + 1 )) (l_cur)) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_13 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_done: (@list Z)) (qv_done: Z) (carry: Z) (r_old: Z) (qv: Z) (rv: Z) (nn: Z) (np: Z) (tp: Z) (tn: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (0 <= nn)) (PreH15 : (nn < nn0)) (PreH16 : (nn0 > 0)) (PreH17 : (nn0 <= INT_MAX)) (PreH18 : (((@Zlength Z) (l_np)) = nn0)) (PreH19 : (((@Zlength Z) (l_cur)) = nn0)) (PreH20 : (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) ))) (PreH21 : (list_within_bound UINT_MOD l_np )) (PreH22 : (list_within_bound UINT_MOD l_cur )) (PreH23 : (list_within_bound UINT_MOD l_done )) (PreH24 : ((list_to_Z (UINT_MOD) (l_done)) = qv_done)) (PreH25 : (0 <= carry)) (PreH26 : (carry <= UINT_MAX)) (PreH27 : (0 <= r_old)) (PreH28 : (r_old < d1_orig)) (PreH29 : (0 <= qv)) (PreH30 : (qv <= UINT_MAX)) (PreH31 : (0 <= rv)) (PreH32 : (rv < d1_orig)) (PreH33 : (qp0 <> 0)) (PreH34 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) ))) (PreH35 : (shift_orig = 0)) (PreH36 : (carry = 0)) (PreH37 : (l_cur = l_np)) (PreH38 : (np = np0)) (PreH39 : (tp = 0)) (PreH40 : (tn = 0)) (PreH41 : (((r_old * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv ))),
  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.undef_seg qp0 0 (nn + 1 ) )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (0 <= nn) ”
  &&  “ (nn < nn0) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_done)) = (nn0 - (nn + 1 ) )) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_done ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_done)) = qv_done) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= UINT_MAX) ”
  &&  “ (0 <= r_old) ”
  &&  “ (r_old < d1_orig) ”
  &&  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d1_orig) ”
  &&  “ (qp0 <> 0) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = (((((list_to_Z (UINT_MOD) (l_done)) * (Z.pow (UINT_MOD) ((nn + 1 ))) ) * d1_orig ) + (r_old * (Z.pow (UINT_MOD) ((nn + 1 ))) ) ) + (list_to_Z (UINT_MOD) (((@sublist Z) (0) ((nn + 1 )) (l_cur)))) )) ”
  &&  “ (shift_orig = 0) ”
  &&  “ (carry = 0) ”
  &&  “ (l_cur = l_np) ”
  &&  “ (np = np0) ”
  &&  “ (tp = 0) ”
  &&  “ (tn = 0) ”
  &&  “ (((r_old * UINT_MOD ) + (Znth nn l_cur 0) ) = ((qv * d1_orig ) + rv )) ”
  &&  (((qp0 + (nn * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_missing_i qp0 nn 0 (nn + 1 ) )
  **  (UIntArray.full np nn0 l_cur )
  **  (UIntArray.seg qp0 (nn + 1 ) nn0 l_done )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_partial_solve_wit_14 :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (shift_orig: Z) (d1_orig: Z) (d0_orig: Z) (di_orig: Z) (l_cur: (@list Z)) (l_q: (@list Z)) (qv: Z) (carry: Z) (tmp_val: Z) (tmp_len: Z) (nn: Z) (r: Z) (np: Z) (tp: Z)  (PreH1 : (0 < d_orig)) (PreH2 : (0 <= shift_orig)) (PreH3 : (shift_orig < 32)) (PreH4 : (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) ))) (PreH5 : ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d1_orig)) (PreH7 : (d1_orig <= UINT_MAX)) (PreH8 : (0 <= d0_orig)) (PreH9 : (d0_orig <= UINT_MAX)) (PreH10 : (0 <= di_orig)) (PreH11 : (di_orig <= UINT_MAX)) (PreH12 : (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH13 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) ))) (PreH14 : (nn = (-1))) (PreH15 : (nn0 > 0)) (PreH16 : (nn0 <= INT_MAX)) (PreH17 : (((@Zlength Z) (l_np)) = nn0)) (PreH18 : (((@Zlength Z) (l_cur)) = nn0)) (PreH19 : (((@Zlength Z) (l_q)) = nn0)) (PreH20 : (list_within_bound UINT_MOD l_np )) (PreH21 : (list_within_bound UINT_MOD l_cur )) (PreH22 : (list_within_bound UINT_MOD l_q )) (PreH23 : ((list_to_Z (UINT_MOD) (l_q)) = qv)) (PreH24 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r ))) (PreH25 : (0 <= r)) (PreH26 : (r < d1_orig)) (PreH27 : (shift_orig > 0)) (PreH28 : (qp0 = 0)) (PreH29 : (np = tp)) (PreH30 : (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) ))) (PreH31 : (0 <= tmp_len)) (PreH32 : (tmp_len <= nn0)) (PreH33 : (nn0 <> 0)),
  (UIntArray.full np0 nn0 l_np )
  **  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
|--
  “ (0 < d_orig) ”
  &&  “ (0 <= shift_orig) ”
  &&  “ (shift_orig < 32) ”
  &&  “ (d1_orig = (d_orig * (Z.pow (2) (shift_orig)) )) ”
  &&  “ ((d_orig * (Z.pow (2) (shift_orig)) ) < UINT_MOD) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1_orig) ”
  &&  “ (d1_orig <= UINT_MAX) ”
  &&  “ (0 <= d0_orig) ”
  &&  “ (d0_orig <= UINT_MAX) ”
  &&  “ (0 <= di_orig) ”
  &&  “ (di_orig <= UINT_MAX) ”
  &&  “ (((di_orig + UINT_MOD ) * (UINT_MOD * d1_orig ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di_orig + UINT_MOD ) + 1 ) * (UINT_MOD * d1_orig ) )) ”
  &&  “ (nn = (-1)) ”
  &&  “ (nn0 > 0) ”
  &&  “ (nn0 <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn0) ”
  &&  “ (((@Zlength Z) (l_cur)) = nn0) ”
  &&  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  “ (list_within_bound UINT_MOD l_cur ) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((qv * d1_orig ) + r )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < d1_orig) ”
  &&  “ (shift_orig > 0) ”
  &&  “ (qp0 = 0) ”
  &&  “ (np = tp) ”
  &&  “ (((carry * (Z.pow (UINT_MOD) (nn0)) ) + (list_to_Z (UINT_MOD) (l_cur)) ) = ((list_to_Z (UINT_MOD) (l_np)) * (Z.pow (2) (shift_orig)) )) ”
  &&  “ (0 <= tmp_len) ”
  &&  “ (tmp_len <= nn0) ”
  &&  “ (nn0 <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD tp tmp_val tmp_len )
  **  (UIntArray.undef_seg tp tmp_len nn0 )
  **  (UIntArray.full np0 nn0 l_np )
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "shift")) # UInt  |-> shift_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d1")) # UInt  |-> d1_orig)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "d0")) # UInt  |->_)
  **  ((&(((RE_const (inv0) (FET_struct "gmp_div_inverse"))) ->ₛ "di")) # UInt  |-> di_orig)
.

Definition mpn_div_qr_1_preinv_bare_entail_optional :=
forall (qp0: Z) (np0: Z) (nn0: Z) (inv0: Z) (l_np: (@list Z)) (d_orig: Z) (qp: Z) (np: Z) (nn: Z) (inv: Z) ,
  (“ (qp0 = qp) ”
  &&  “ (np0 = np) ”
  &&  “ (nn0 = nn) ”
  &&  “ (inv0 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np ) ”
  &&  (optional_q_undef qp nn )
  **  (UIntArray.full np nn l_np )
  **  (store_div_inverse inv 1 d_orig ))
|--
EX (qp0_2: Z) (np0_2: Z) (nn0_2: Z) (inv0_2: Z) (l_np_2: (@list Z)) (d_orig_2: Z) ,
(orp
  (“ (qp0_2 = qp) ”
  &&  “ (np0_2 = np) ”
  &&  “ (nn0_2 = nn) ”
  &&  “ (inv0_2 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np_2)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np_2 ) ”
  &&  “ (qp <> 0) ”
  &&  “ (qp <> np) ”
  &&  (UIntArray.undef_full qp nn )
  **  (UIntArray.full np nn l_np_2 )
  **  (store_div_inverse inv 1 d_orig_2 ))
  (“ (qp0_2 = qp) ”
  &&  “ (np0_2 = np) ”
  &&  “ (nn0_2 = nn) ”
  &&  “ (inv0_2 = inv) ”
  &&  “ (nn > 0) ”
  &&  “ (nn <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l_np_2)) = nn) ”
  &&  “ (list_within_bound UINT_MOD l_np_2 ) ”
  &&  “ (qp = 0) ”
  &&  (UIntArray.full np nn l_np_2 )
  **  (store_div_inverse inv 1 d_orig_2 )))
  **
  (ALL (retval: Z),
(orp
  (EX (l_q_2: (@list Z))  (qv_2: Z) ,
  “ (((@Zlength Z) (l_q_2)) = nn0_2) ”
  &&  “ (list_within_bound UINT_MOD l_q_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_2)) = qv_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np_2)) = ((qv_2 * d_orig_2 ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig_2) ”
  &&  “ (qp0_2 <> 0) ”
  &&  (UIntArray.full qp0_2 nn0_2 l_q_2 )
  **  (UIntArray.full np0_2 nn0_2 l_np_2 )
  **  (store_div_inverse inv0_2 1 d_orig_2 ))
  (EX (l_q_3: (@list Z))  (qv_3: Z) ,
  “ (((@Zlength Z) (l_q_3)) = nn0_2) ”
  &&  “ (list_within_bound UINT_MOD l_q_3 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q_3)) = qv_3) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np_2)) = ((qv_3 * d_orig_2 ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig_2) ”
  &&  “ (qp0_2 = 0) ”
  &&  (UIntArray.full np0_2 nn0_2 l_np_2 )
  **  (store_div_inverse inv0_2 1 d_orig_2 )))
  -*
  (EX (l_q: (@list Z))  (qv: Z) ,
  “ (((@Zlength Z) (l_q)) = nn0) ”
  &&  “ (list_within_bound UINT_MOD l_q ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_q)) = qv) ”
  &&  “ ((list_to_Z (UINT_MOD) (l_np)) = ((qv * d_orig ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < d_orig) ”
  &&  (optional_q_full qp0 nn0 l_q )
  **  (UIntArray.full np0 nn0 l_np )
  **  (store_div_inverse inv0 1 d_orig )))
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_1 : mpn_div_qr_1_preinv_safety_wit_1.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_2 : mpn_div_qr_1_preinv_safety_wit_2.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_3 : mpn_div_qr_1_preinv_safety_wit_3.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_4 : mpn_div_qr_1_preinv_safety_wit_4.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_5 : mpn_div_qr_1_preinv_safety_wit_5.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_6 : mpn_div_qr_1_preinv_safety_wit_6.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_7 : mpn_div_qr_1_preinv_safety_wit_7.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_8 : mpn_div_qr_1_preinv_safety_wit_8.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_9 : mpn_div_qr_1_preinv_safety_wit_9.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_10 : mpn_div_qr_1_preinv_safety_wit_10.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_11 : mpn_div_qr_1_preinv_safety_wit_11.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_12 : mpn_div_qr_1_preinv_safety_wit_12.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_13 : mpn_div_qr_1_preinv_safety_wit_13.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_14 : mpn_div_qr_1_preinv_safety_wit_14.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_15 : mpn_div_qr_1_preinv_safety_wit_15.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_16 : mpn_div_qr_1_preinv_safety_wit_16.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_17 : mpn_div_qr_1_preinv_safety_wit_17.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_18 : mpn_div_qr_1_preinv_safety_wit_18.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_19 : mpn_div_qr_1_preinv_safety_wit_19.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_20 : mpn_div_qr_1_preinv_safety_wit_20.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_21 : mpn_div_qr_1_preinv_safety_wit_21.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_22 : mpn_div_qr_1_preinv_safety_wit_22.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_23 : mpn_div_qr_1_preinv_safety_wit_23.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_24 : mpn_div_qr_1_preinv_safety_wit_24.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_25 : mpn_div_qr_1_preinv_safety_wit_25.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_26 : mpn_div_qr_1_preinv_safety_wit_26.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_27 : mpn_div_qr_1_preinv_safety_wit_27.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_28 : mpn_div_qr_1_preinv_safety_wit_28.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_29 : mpn_div_qr_1_preinv_safety_wit_29.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_30 : mpn_div_qr_1_preinv_safety_wit_30.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_31 : mpn_div_qr_1_preinv_safety_wit_31.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_32 : mpn_div_qr_1_preinv_safety_wit_32.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_33 : mpn_div_qr_1_preinv_safety_wit_33.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_34 : mpn_div_qr_1_preinv_safety_wit_34.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_35 : mpn_div_qr_1_preinv_safety_wit_35.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_36 : mpn_div_qr_1_preinv_safety_wit_36.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_37 : mpn_div_qr_1_preinv_safety_wit_37.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_38 : mpn_div_qr_1_preinv_safety_wit_38.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_39 : mpn_div_qr_1_preinv_safety_wit_39.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_40 : mpn_div_qr_1_preinv_safety_wit_40.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_41 : mpn_div_qr_1_preinv_safety_wit_41.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_42 : mpn_div_qr_1_preinv_safety_wit_42.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_43 : mpn_div_qr_1_preinv_safety_wit_43.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_44 : mpn_div_qr_1_preinv_safety_wit_44.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_45 : mpn_div_qr_1_preinv_safety_wit_45.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_46 : mpn_div_qr_1_preinv_safety_wit_46.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_47 : mpn_div_qr_1_preinv_safety_wit_47.
Axiom proof_of_mpn_div_qr_1_preinv_safety_wit_48 : mpn_div_qr_1_preinv_safety_wit_48.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_1_1 : mpn_div_qr_1_preinv_entail_wit_1_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_1_2 : mpn_div_qr_1_preinv_entail_wit_1_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_2_1 : mpn_div_qr_1_preinv_entail_wit_2_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_2_2 : mpn_div_qr_1_preinv_entail_wit_2_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_3_1 : mpn_div_qr_1_preinv_entail_wit_3_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_3_2 : mpn_div_qr_1_preinv_entail_wit_3_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_3_3 : mpn_div_qr_1_preinv_entail_wit_3_3.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_3_4 : mpn_div_qr_1_preinv_entail_wit_3_4.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_4_1 : mpn_div_qr_1_preinv_entail_wit_4_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_4_2 : mpn_div_qr_1_preinv_entail_wit_4_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_5_1 : mpn_div_qr_1_preinv_entail_wit_5_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_5_2 : mpn_div_qr_1_preinv_entail_wit_5_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_5_3 : mpn_div_qr_1_preinv_entail_wit_5_3.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_5_4 : mpn_div_qr_1_preinv_entail_wit_5_4.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_6_1 : mpn_div_qr_1_preinv_entail_wit_6_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_6_2 : mpn_div_qr_1_preinv_entail_wit_6_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_6_3 : mpn_div_qr_1_preinv_entail_wit_6_3.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_6_4 : mpn_div_qr_1_preinv_entail_wit_6_4.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_7_1 : mpn_div_qr_1_preinv_entail_wit_7_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_7_2 : mpn_div_qr_1_preinv_entail_wit_7_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_7_3 : mpn_div_qr_1_preinv_entail_wit_7_3.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_7_4 : mpn_div_qr_1_preinv_entail_wit_7_4.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_8_1 : mpn_div_qr_1_preinv_entail_wit_8_1.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_8_2 : mpn_div_qr_1_preinv_entail_wit_8_2.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_8_3 : mpn_div_qr_1_preinv_entail_wit_8_3.
Axiom proof_of_mpn_div_qr_1_preinv_entail_wit_8_4 : mpn_div_qr_1_preinv_entail_wit_8_4.
Axiom proof_of_mpn_div_qr_1_preinv_return_wit_1 : mpn_div_qr_1_preinv_return_wit_1.
Axiom proof_of_mpn_div_qr_1_preinv_return_wit_2 : mpn_div_qr_1_preinv_return_wit_2.
Axiom proof_of_mpn_div_qr_1_preinv_return_wit_3 : mpn_div_qr_1_preinv_return_wit_3.
Axiom proof_of_mpn_div_qr_1_preinv_return_wit_4 : mpn_div_qr_1_preinv_return_wit_4.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_1 : mpn_div_qr_1_preinv_partial_solve_wit_1.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_2 : mpn_div_qr_1_preinv_partial_solve_wit_2.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_3 : mpn_div_qr_1_preinv_partial_solve_wit_3.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_4 : mpn_div_qr_1_preinv_partial_solve_wit_4.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_5 : mpn_div_qr_1_preinv_partial_solve_wit_5.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_6 : mpn_div_qr_1_preinv_partial_solve_wit_6.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_7 : mpn_div_qr_1_preinv_partial_solve_wit_7.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_8_pure : mpn_div_qr_1_preinv_partial_solve_wit_8_pure.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_8 : mpn_div_qr_1_preinv_partial_solve_wit_8.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_9_pure : mpn_div_qr_1_preinv_partial_solve_wit_9_pure.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_9 : mpn_div_qr_1_preinv_partial_solve_wit_9.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_10_pure : mpn_div_qr_1_preinv_partial_solve_wit_10_pure.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_10 : mpn_div_qr_1_preinv_partial_solve_wit_10.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_11_pure : mpn_div_qr_1_preinv_partial_solve_wit_11_pure.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_11 : mpn_div_qr_1_preinv_partial_solve_wit_11.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_12 : mpn_div_qr_1_preinv_partial_solve_wit_12.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_13 : mpn_div_qr_1_preinv_partial_solve_wit_13.
Axiom proof_of_mpn_div_qr_1_preinv_partial_solve_wit_14 : mpn_div_qr_1_preinv_partial_solve_wit_14.
Axiom proof_of_mpn_div_qr_1_preinv_bare_entail_optional : mpn_div_qr_1_preinv_bare_entail_optional.

End VC_Correct.
